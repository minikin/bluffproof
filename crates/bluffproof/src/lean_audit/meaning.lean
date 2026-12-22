
/-! The checks of what the project's text means. They elaborate and run tactics, which need the
simp lemmas and instances of the loaded modules, so this program loads environment extensions. It
runs after the main audit has found no entry that would run project code here, and it can only add
failures. It sees only what the compiled modules export: no local notation, variable or instance of
a file reaches it. -/

open Lean Meta Elab in
private def tacticCloses (goal : MVarId) (tactic : Syntax) : MetaM Bool :=
  withoutModifyingState do
    try
      let remaining ← Term.TermElabM.run' <| Term.withoutErrToSorry <|
        Tactic.run goal (Tactic.withoutRecover (Tactic.evalTactic tactic))
      unless remaining.isEmpty && (← goal.isAssigned) do return false
      goal.withContext do
        let proof ← instantiateMVars (mkMVar goal)
        -- Tactic evaluation can still close a goal with a synthetic sorry after an error.
        if proof.hasSorry || proof.hasMVar then return false
        match Kernel.check (← getEnv) (← getLCtx) proof with
        | .ok proofType => isDefEq proofType (← goal.getType)
        | .error _ => return false
    catch _ =>
      return false

open Lean in
private def isEvaluateConst (model name : Name) : Bool :=
  -- The exact names. A private declaration of another module can have the same user name.
  name == model ++ `evaluate || name == model ++ `evalWireJson

open Lean Meta in
private def modelHelpers (model : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? model | return #[]
  env.header.moduleData[idx.toNat]!.constNames.filterM fun name => do
    let userName := privateToUserName name
    if !model.isPrefixOf userName || isEvaluateConst model name || userName.isInternalDetail
        || env.isProjectionFn name || isInstanceCore env name then
      return false
    let some (.defnInfo info) := env.find? name | return false
    return !(← isRecursiveDefinition name) && !info.value.getUsedConstants.contains name

open Lean in
private partial def collectMaximal (select : Expr → Bool) (expr : Expr)
    (found : Array Expr := #[]) : Array Expr :=
  if select expr then
    if found.contains expr then found else found.push expr
  else
    match expr with
    | .app .. => expr.getAppArgs.foldl (fun acc arg => collectMaximal select arg acc)
        (collectMaximal select expr.getAppFn found)
    | .lam _ type body _ | .forallE _ type body _ =>
        collectMaximal select body (collectMaximal select type found)
    | .letE _ type value body _ =>
        collectMaximal select body (collectMaximal select value (collectMaximal select type found))
    | .mdata _ inner | .proj _ _ inner => collectMaximal select inner found
    | _ => found

open Lean Meta in
private def generalizeInContext (goal : MVarId) (terms : Array Expr) :
    MetaM (Array FVarId × MVarId) := goal.withContext do
  if terms.isEmpty then return (#[], goal)
  let lctx ← getLCtx
  let hypotheses := lctx.getFVarIds.filter fun id => !(lctx.get! id).isImplementationDetail
  let terms := terms.qsort fun lhs rhs => lhs.approxDepth < rhs.approxDepth
  let (_, locals, goal) ← goal.generalizeHyp (terms.map fun expr => { expr }) hypotheses
  return (locals, goal)

open Lean in
private def rootedInGeneralized (env : Environment) (locals : Array FVarId) : Expr → Bool
  | .fvar id => locals.contains id
  | .proj _ _ obj | .mdata _ obj => rootedInGeneralized env locals obj
  | expr@(.app _ obj) =>
      expr.getAppFn.constName?.any env.isProjectionFn && rootedInGeneralized env locals obj
  | _ => false

open Lean Meta in
private def isOptionType (type : Expr) : MetaM Bool :=
  return (← whnfR type).isAppOfArity ``Option 1

open Lean Meta Elab in
/-- Closes `goal` by cases on at most three values that `splits` accepts the type of: variables in
`locals`, and fields of them. -/
private def closesBySplitting (goal : MVarId) (locals : Array FVarId)
    (splits : Expr → MetaM Bool) : MetaM Bool :=
  goal.withContext do
    let env ← getEnv
    let fromGeneralized := rootedInGeneralized env locals
    let target ← goal.getType
    let mut variables := #[]
    let mut projections := #[]
    let lctx ← getLCtx
    let candidates := lctx.getFVarIds.foldl (fun acc id =>
      collectMaximal fromGeneralized (lctx.get! id).type acc) (collectMaximal fromGeneralized target)
    for expr in candidates do
      if !expr.hasLooseBVars && (← splits (← inferType expr)) then
        if let .fvar id := expr then
          variables := variables.push id
        else
          projections := projections.push expr
    let selected := projections.extract 0 (3 - variables.size)
    if variables.isEmpty && selected.isEmpty then return false
    let (generalized, splitGoal) ← generalizeInContext goal selected
    splitGoal.withContext do
      let mut split ← `(tactic| first | (simp_all; done) | (omega; done) | (decide; done))
      for id in (variables ++ generalized).extract 0 3 |>.reverse do
        let ident := mkIdent (← id.getUserName)
        let target ← `(Parser.Tactic.elimTarget| $ident:ident)
        split ← `(tactic| cases $target <;> $split:tactic)
      tacticCloses splitGoal split

open Lean Meta Elab in
private def solveGeneralized (locals : Array FVarId) (body : Expr) : MetaM Bool := do
  let goal := (← mkFreshExprSyntheticOpaqueMVar body).mvarId!
  let solve ← `(tactic| first | (rfl; done) | (trivial; done) | (decide; done) | (omega; done) | (simp_all; done))
  if ← tacticCloses goal solve then
    return true
  closesBySplitting goal locals fun type => do
    return (← isDefEq type (mkConst ``Bool)) || (← isOptionType type)

open Lean Meta in
private def modelIndependent (model : Name) (isModel : Expr → Bool) (hyps : Array Expr)
    (body : Expr) : MetaM Bool := do
  let calls := hyps.foldl (fun acc hyp => collectMaximal isModel hyp acc) (collectMaximal isModel body)
  let original ← mkFreshExprSyntheticOpaqueMVar body
  let (locals, goal) ← generalizeInContext original.mvarId! calls
  let helpers ← modelHelpers model
  goal.withContext do
    let params := (← getLCtx).getFVarIds
    let type ← mkForallFVars (params.map mkFVar) (← goal.getType)
    let expanded ← deltaExpand type helpers.contains
    withLCtx {} #[] do
      forallTelescope expanded fun vars target => do
        let fresh := (params.zip vars).filterMap fun (old, var) =>
          if locals.contains old then some var.fvarId! else none
        solveGeneralized fresh target

private def reject (code : String) (subject : Name) (reason : String) : IO Unit :=
  emit "rejected" [("message", .str s!"{code}:{subject}:{reason}")]

open Lean Meta in
private def auditBddTheorem (model : Name) (name : Name) (type : Expr) : MetaM Unit := do
  withCanUnfoldPred (fun cfg info =>
    if isEvaluateConst model info.name then pure false else canUnfoldDefault cfg info) do
    forallTelescopeReducing type fun fvars body => do
      let body ← Core.betaReduce (← zetaReduce body)
      let hyps ← fvars.mapM fun hyp => do Core.betaReduce (← zetaReduce (← inferType hyp))
      let valueFVars ← fvars.filterM fun var => do return !(← isProp (← inferType var))
      let statements := hyps.push body
      let isModel := fun (expr : Expr) => expr.getAppFn.constName?.any (isEvaluateConst model)
      if !statements.any (fun expr => expr.getUsedConstants.any (isEvaluateConst model)) then
        reject "VACUOUS_THM" name "missing model reference"
      else if !statements.any (fun statement => (statement.find? fun expr => expr.isApp && isModel expr
          && expr.getAppArgs.any fun arg => valueFVars.any fun var => arg.containsFVar var.fvarId!).isSome) then
        reject "VACUOUS_THM" name "missing universal input parameter"
      else
        let falseGoal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
        let contradict ← `(tactic| first | (contradiction; done) | (trivial; done) | (omega; done) | (simp_all; done))
        if (← tacticCloses falseGoal.mvarId! contradict)
            || (← closesBySplitting falseGoal.mvarId! (valueFVars.map (·.fvarId!)) isOptionType) then
          reject "VACUOUS_THM" name "contradictory hypothesis"
        else if ← modelIndependent model (fun expr => !expr.hasLooseBVars && isModel expr) hyps body then
          reject "VACUOUS_THM" name "tautological conclusion"

open Lean Meta in
private def wireDeclarationRange (name : Name) : MetaM (Option DeclarationRanges) := do
  for candidate in [name, name.getPrefix, name.getPrefix.getPrefix] do
    if let some ranges ← findDeclarationRanges? candidate then
      return some ranges
  return none

open Lean Meta in
private def auditBddWire (fromToolchain : Array Bool) (model : Name) (blocks : Blocks) :
    MetaM Unit := do
  let env ← getEnv
  let wire := model ++ `evalWireJson
  let evaluate := model ++ `evaluate
  let some (.defnInfo wireInfo) := env.find? wire
    | reject "INVALID_WIRE" model "missing evalWireJson definition"
  for (name, block) in [(wire, blocks.wire), (model ++ `SpecInput, blocks.types),
      (model ++ `SpecOutput, blocks.types)] do
    unless (← findDeclarationRanges? name).any (block.contains ·.range.pos.line) do
      reject "INVALID_WIRE" model s!"{name} is not declared in its generated block"
      return
  let signature := (env.find? evaluate).map (·.type)
  let expected := mkForall `input .default (mkConst (model ++ `SpecInput)) (mkConst (model ++ `SpecOutput))
  unless signature.any fun type => type == expected && type.binderInfo == .default do
    reject "INVALID_MODEL" evaluate "its type must be exactly `SpecInput → SpecOutput`, with no other argument"
    return
  let mut pending := wireInfo.value.getUsedConstants
  unless pending.contains evaluate do
    reject "INVALID_WIRE" model s!"evalWireJson does not reference {evaluate}"
    return
  let mut seen : Std.HashSet Name := {}
  while let some name := pending.back? do
    pending := pending.pop
    if name == evaluate || name == wire || seen.contains name then
      continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if fromToolchain[idx.toNat]! || owner == `Specs.OracleWire then
      continue
    let userName := privateToUserName name
    if owner != model then
      reject "INVALID_WIRE" model s!"evalWireJson uses external declaration {userName}"
      return
    let ranges ← wireDeclarationRange name
    unless ranges.any (fun ranges =>
        blocks.types.contains ranges.range.pos.line) do
      reject "INVALID_WIRE" model s!"evalWireJson uses handwritten declaration {userName}"
      return
    match env.find? name with
    | some (.defnInfo info) => pending := pending ++ info.value.getUsedConstants
    | some (.thmInfo info) => pending := pending ++ info.value.getUsedConstants
    | _ => pure ()

open Lean Meta in
/-- What can be checked of a spec without a feature file, whose `evaluate` and `evalWireJson` have
no fixed form: an instance argument is not visible where `evaluate` is called, and a decoder that
does not use the model makes the oracle answer with something else than what is proved. -/
private def auditHandWritten (fromToolchain : Array Bool) (model : Name) : MetaM Unit := do
  let env ← getEnv
  let evaluate := model ++ `evaluate
  let some info := env.find? evaluate | return
  forallTelescopeReducing info.type fun params _ => do
    for param in params do
      if (← param.fvarId!.getBinderInfo).isInstImplicit then
        reject "INVALID_MODEL" evaluate s!"it has the instance argument `{← ppExpr (← inferType param)}`, which a call does not show. Make it an ordinary argument"
        return
  let some wire := env.find? (model ++ `evalWireJson) | return
  let mut pending := (wire.value? (allowOpaque := true)).toArray.flatMap (·.getUsedConstants)
  let mut seen : Std.HashSet Name := {}
  while let some name := pending.back? do
    pending := pending.pop
    if name == evaluate then return
    if seen.contains name then continue
    seen := seen.insert name
    let some index := env.getModuleIdxFor? name | continue
    if fromToolchain[index.toNat]! then continue
    if let some value := (env.find? name).bind (·.value? (allowOpaque := true)) then
      pending := pending ++ value.getUsedConstants
  reject "INVALID_WIRE" model s!"evalWireJson does not use {evaluate}, so the oracle would answer with something else than the model"

/-! ## Statements, examples and the decoder, elaborated again -/

namespace Meaning

open Lean Meta Elab

/-- A loaded project file. -/
structure File where
  module : Name
  spec? : Option AuditSpec
  header : Source.Header

/-- What the scan of the files collects for the checks of names and instances. -/
structure Scopes where
  /-- Every namespace that some text stands in or opens. -/
  namespaces : NameSet := {}
  opens : Array OpenDecl := #[]
  /-- The lines of the `instance` commands, by module. -/
  instances : Array (Name × LineRange) := #[]

private def lines (header : Source.Header) (stx : Syntax) : LineRange :=
  let line (position? : Option String.Pos.Raw) := header.input.fileMap.toPosition (position?.getD 0) |>.line
  (line stx.getPos?, line stx.getTailPos?)

/-- `declId` with the last part of its name replaced, so that it stands in the same namespace. -/
private def rename (declId : Syntax) (name : Name) : Syntax :=
  declId.setArg 0 (mkIdentFrom declId[0] (declId[0].getId.getPrefix ++ name))

private def fullName (scope : Command.Scope) (name : Name) : Name :=
  if (`_root_).isPrefixOf name then name.replacePrefix `_root_ .anonymous
  else scope.currNamespace ++ name

private def elaborate (header : Source.Header) (state : Command.State) (command : Syntax) :
    IO (Except String Environment) := do
  let context := { fileName := header.input.fileName, fileMap := header.input.fileMap,
                   snap? := none, cancelTk? := none }
  match ← ((Command.elabCommand command).run context |>.run { state with messages := {} }).toBaseIO with
  | .error error => return .error (← error.toMessageData.toString)
  | .ok ((), after) =>
    match after.messages.toList.find? fun message =>
        message.severity matches .error || message.data.hasTag (· == `hasSorry) with
    | some message => return .error (← message.data.toString)
    | none => return .ok after.env

private def noModifiers (modifiers : Syntax) : Syntax :=
  modifiers.setArgs (modifiers.getArgs.map fun _ => mkNullNode)

private def sameMeaning (env : Environment) (options : Options) (one other : Expr) : IO Bool := do
  if one == other then return true
  let context := { fileName := "<meaning>", fileMap := default, options }
  try
    let (same, _) ← (isDefEq one other).run'.toIO context { env }
    return same
  catch _ => return false

/-- Elaborates the statement of a theorem again and compares it with the compiled one. -/
private def checkStatement (file : File) (state : Command.State) (command : Syntax) : IO Unit := do
  let scope := state.scopes.head!
  let declaration := command[1]
  let name := fullName scope declaration[1][0].getId
  let isOwn := (state.env.getModuleIdxFor? name).any fun index =>
    state.env.header.moduleNames[index.toNat]? == some file.module
  let declared := if isOwn then name else mkPrivateNameCore file.module name
  let some info := state.env.find? declared
    | reject "STATEMENT" name "the compiled module does not declare this theorem"
  let copy := `«statement of the theorem»
  let statement := mkNode ``Parser.Command.axiom
    #[mkAtom "axiom ", rename declaration[1] copy, declaration[2]]
  match ← elaborate file.header state (mkNode command.getKind #[noModifiers command[0], statement]) with
  | .error text => reject "STATEMENT" name s!"its statement does not elaborate on its own: {text}"
  | .ok env =>
    let some again := env.find? (name.getPrefix ++ copy)
      | reject "STATEMENT" name "its statement does not elaborate on its own"
    let sameLevels := again.levelParams.length == info.levelParams.length
    let type := again.instantiateTypeLevelParams (info.levelParams.map mkLevelParam)
    unless sameLevels && (← sameMeaning env scope.opts type info.type) do
      reject "STATEMENT" name "the compiled theorem states something else than its text. Remove what changes the meaning of the text, such as a notation, a variable or a local instance"

/-- Elaborates the generated decoder again and compares it with the compiled one. -/
private def checkWire (file : File) (state : Command.State) (command : Syntax) : IO Unit := do
  let scope := state.scopes.head!
  let wire := file.module ++ `evalWireJson
  let copy := `«copy of the decoder»
  let definition := command[1].setArg 1 (rename command[1][1] copy)
  match ← elaborate file.header state (command.setArg 1 definition) with
  | .error text => reject "INVALID_WIRE" file.module s!"the generated evalWireJson does not elaborate on its own: {text}"
  | .ok env =>
    let same ← match (env.find? (file.module ++ copy)).bind (·.value?), (env.find? wire).bind (·.value?) with
      | some again, some compiled => sameMeaning env scope.opts again compiled
      | _, _ => pure false
    unless same do
      reject "INVALID_WIRE" file.module "the compiled evalWireJson differs from its generated text"

private def checkExample (file : File) (state : Command.State) (command : Syntax) : IO Unit := do
  if let .error text ← elaborate file.header state command then
    reject "EXAMPLE" file.module s!"the generated example on line {(lines file.header command).1} does not hold on its own: {text}"

/-- Calls `visit` with every declaration in `command` and the scope it stands in. -/
private partial def forDeclarations (state : Command.State) (header : Source.Header)
    (command : Syntax) (visit : Command.State → Syntax → IO Unit) : IO Unit := do
  match command.getKind with
  | ``Parser.Command.declaration => visit state command
  | ``Parser.Command.mutual =>
    for command in command[1].getArgs do forDeclarations state header command visit
  | ``Parser.Command.in =>
    forDeclarations (← Source.enterScope header.input state command[0]) header command[2] visit
  | _ => pure ()

private def prefixes : Name → List Name
  | .anonymous => []
  | .str parent part => .str parent part :: prefixes parent
  | .num parent part => .num parent part :: prefixes parent

/-- Reads a file, runs the checks of a spec and collects the scopes. -/
def checkFile (env : Environment) (options : Options) (file : File) (scopes : IO.Ref Scopes) :
    IO Unit := do
  let examples ← IO.mkRef 0
  let wires ← IO.mkRef 0
  -- Private declarations of a file resolve in its own module only.
  let env := env.setMainModule file.module
  let error? ← Source.forCommands file.header env options fun state command => do
    forDeclarations state file.header command fun state command => do
      let scope := state.scopes.head!
      let declaration := command[1]
      let kind := declaration.getKind
      let inner := if declaration[1].isOfKind ``Parser.Command.declId then
          fullName scope declaration[1][0].getId |>.getPrefix
        else scope.currNamespace
      scopes.modify fun scopes => { scopes with
        namespaces := (prefixes inner ++ scope.openDecls.filterMap fun
          | .simple name _ => some name
          | .explicit .. => none).foldl .insert scopes.namespaces
        opens := scope.openDecls.foldl (init := scopes.opens) fun opens decl =>
          if opens.any (toString · == toString decl) then opens else opens.push decl }
      if kind == ``Parser.Command.instance
          || (command[0].find? (·.isOfKind ``Parser.Attr.instance)).isSome then
        scopes.modify fun scopes =>
          { scopes with instances := scopes.instances.push (file.module, lines file.header command) }
      let some spec := file.spec? | return
      if kind == ``Parser.Command.theorem then checkStatement file state command
      let some blocks := spec.blocks? | return
      let (line, _) := lines file.header declaration
      if kind == ``Parser.Command.example && blocks.examples.contains line then
        examples.modify (· + 1)
        checkExample file state command
      if kind == ``Parser.Command.definition && blocks.wire.contains line
          && fullName scope declaration[1][0].getId == file.module ++ `evalWireJson then
        wires.modify (· + 1)
        checkWire file state command
  if let some (line, text) := error? then
    reject "SOURCE" file.module s!"line {line}: {text}"
  if let some { blocks? := some _, module } := file.spec? then
    unless (← wires.get) == 1 do
      reject "INVALID_WIRE" module "the generated block holds no evalWireJson definition"
    emit "examples" [("module", jsonName module), ("count", ← examples.get)]

/-! ## Instances -/

/-- Whether `type` names a type that the project declares. Definitions that Lean unfolds when it
looks for an instance do not count: an instance for `abbrev Cents := Nat` is one for `Nat`. -/
private def namesProjectType (isProject : Name → Bool) (type : Expr) : MetaM Bool := do
  let type ← withReducibleAndInstances <| reduce type (explicitOnly := false) (skipTypes := false)
  let env ← getEnv
  return (type.find? fun
    | .const name _ => isProject name && match env.find? name with
      | some info => info.type.getForallBody.isSort
      | none => false
    | _ => false).isSome

/-- A second `Decidable` or proof cannot change what a statement means. -/
private def carriesProof (goal : Expr) : MetaM Bool := do
  return goal.isAppOf ``Decidable || (← isProp goal)

def checkInstance (isProject : Name → Bool) (handWritten : Bool) (name : Name) :
    MetaM Unit := do
  let info ← getConstInfo name
  forallTelescopeReducing info.type fun params goal => do
    -- An abbreviation of a class is that class.
    let goal ← whnfR goal
    let .const cls _ := goal.getAppFn | return
    if ← carriesProof goal then return
    let outputs := (getOutParamPositions? (← getEnv) cls).getD #[]
    let inputs := goal.getAppArgs.zipIdx.filterMap fun (arg, position) =>
      if outputs.contains position then none else some arg
    unless isProject cls || (← inputs.anyM (namesProjectType isProject)) do
      reject "INSTANCE" name s!"it is for `{← ppExpr goal}`, which names no type of the project, so it changes what ordinary text such as a number or an operator means. Define a type of your own, or a function"
      return
    unless handWritten do return
    let found? ← withoutModifyingEnv do
      modifyEnv fun env => instanceExtension.modifyState env (·.eraseCore name)
      try synthInstance? goal catch _ => pure none
    let some found := found? | return
    let own := mkAppN (.const name (info.levelParams.map mkLevelParam)) params
    unless ← (try isDefEq own found catch _ => pure false) do
      reject "INSTANCE" name s!"`{← ppExpr goal}` already has the instance `{← ppExpr found}`, so this one changes what the same text means. Remove one of them, for example from a `deriving` clause"

/-! ## Names -/

/-- Replaces the leading implicit arguments of `type` by metavariables, and returns those that are
instances. -/
private partial def openImplicit (type : Expr) (instances : Array Expr := #[]) :
    MetaM (Array Expr × Expr) := do
  match type with
  | .forallE _ domain body info =>
    if info.isExplicit then return (instances, type)
    let arg ← mkFreshExprMVar domain
    openImplicit (body.instantiate1 arg) (if info.isInstImplicit then instances.push arg else instances)
  | _ => return (instances, type)

private def coercionClasses : List Name :=
  [``Coe, ``CoeOut, ``CoeTail, ``CoeHead, ``CoeDep, ``CoeT, ``CoeOTC, ``CoeHTC, ``CoeHTCT, ``CoeFun, ``CoeSort]

/-- The head of the type that the instance `name` coerces from, or `anonymous` when it is a variable.
`none` when it is no coercion. -/
def coercionSource? (name : Name) : MetaM (Option Name) := do
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless coercionClasses.any goal.isAppOf do return none
    return (← whnfR goal.appFn!.getAppArgs[0]!).getAppFn.constName?.getD .anonymous

/-- Whether text that names `other` could stand where `name` does, so that a reader may take one
for the other. -/
private def standsIn (isProject : Name → Bool) (coerced : Array Name) (name other : Name) :
    MetaM Bool := do
  let type := (← getConstInfo name).type
  let other ← getConstInfo other
  let otherType := other.instantiateTypeLevelParams (← mkFreshLevelMVars other.levelParams.length)
  let arity? (type : Expr) : MetaM (Option Nat) := forallTelescopeReducing type fun args body => do
    unless body.isSort do return none
    return some (← args.filterM fun arg => return (← arg.fvarId!.getBinderInfo).isExplicit).size
  -- Lean puts a `Bool` where a proposition is expected, and the other way round.
  let truth? (type : Expr) : MetaM (Option Nat) := forallTelescopeReducing type fun args body => do
    unless body.isProp || (← whnfR body).isConstOf ``Bool do return none
    return some (← args.filterM fun arg => return (← arg.fvarId!.getBinderInfo).isExplicit).size
  let mixed := match ← truth? type, ← truth? otherType with
    | some own, some other => own == other
    | _, _ => false
  match ← arity? type, ← arity? otherType with
  | some own, some other => return own == other
  | none, none => pure ()
  | _, _ => unless mixed do return false
  -- Text that puts a value of a project type here has no meaning with the other name, unless the
  -- types agree. A result with a coercion can still have one.
  let ownTypes ← forallTelescopeReducing type fun args body => do
    let args ← args.filterM fun arg => return (← arg.fvarId!.getBinderInfo).isExplicit
    let types ← args.mapM fun arg => inferType arg
    let head := (← whnfR body).getAppFn.constName?.getD .anonymous
    let fixed := !coerced.contains head && !coerced.contains .anonymous
    (if fixed then types.push body else types).anyM (namesProjectType isProject)
  unless ownTypes do return true
  if mixed then return false
  let (_, type) ← openImplicit type
  let (instances, otherType) ← openImplicit otherType
  unless ← isDefEq type otherType do return false
  instances.allM fun arg => do
    let goal ← instantiateMVars (← inferType arg)
    if goal.hasExprMVar then return true
    return (← synthInstance? goal).isSome


/-- Refuses a declaration that a name of the toolchain, or of an outer namespace, no longer reaches
because of where some text stands. -/
def checkNames (inToolchain isProject : Name → Bool) (scopes : Scopes) (coerced : Array Name)
    (name : Name) : MetaM Unit := do
  let env ← getEnv
  let user := (privateToUserName? name).getD name
  if user.isInternalDetail || (env.find? name).any (·.isTheorem) || isAuxRecursor env name
      || isNoConfusion env name || name matches .str _ "noConfusionType" || (env.find? name) matches some (.recInfo _) then return
  for outer in prefixes user.getPrefix do
    unless scopes.namespaces.contains outer do continue
    let short := user.replacePrefix outer .anonymous
    if short.isAtomic && isProtected env name then continue
    let mut hidden : Array Name := #[]
    if inToolchain short then hidden := hidden.push short
    hidden := hidden ++ ((getAliases env short (skipProtected := false)).filter inToolchain).toArray
    for decl in scopes.opens do
      match decl with
      | .simple namespace_ hiding_ =>
        if inToolchain (namespace_ ++ short) && !hiding_.contains short then
          hidden := hidden.push (namespace_ ++ short)
      | .explicit id target => if id == short && inToolchain target then hidden := hidden.push target
    for parent in prefixes outer.getPrefix do
      let other := parent ++ short
      if isProject other && other != name then hidden := hidden.push other
    for other in hidden do
      if ← standsIn isProject coerced name other then
        reject "NAME" (privateToUserName name) s!"in the namespace `{outer}` the text `{short}` means this declaration and hides `{other}`{if inToolchain other then " of Lean" else ""}. Rename it, or keep other declarations out of that namespace"
        return

end Meaning

open Lean Meta in
unsafe def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "expected one input file"
  let input ← readInput path
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let sources ← IO.ofExcept (Source.readFiles json)
  let options : Options ← IO.ofExcept do
    (← (← json.getObjVal? "options").getObj?).toList.foldlM (init := {}) fun options (name, value) =>
      match value with
      | .bool value => return options.setBool name.toName value
      | value => return options.set name.toName (← value.getNat?)
  enableInitializersExecution
  let modules := input.specs.map (·.module)
  let (env, fromToolchain) ← loadModules input modules (loadExts := true)
  let run (check : MetaM Unit) : IO Unit := do
    let ctx := { fileName := "<audit>", fileMap := default, options, initHeartbeats := ← IO.getNumHeartbeats }
    discard <| check.run'.toIO ctx { env }
  let owned (project : Bool) (name : Name) : Bool := match env.getModuleIdxFor? name with
    | some index => fromToolchain[index.toNat]! != project
    | none => false
  let scopes ← IO.mkRef ({} : Meaning.Scopes)
  for module in env.header.moduleNames, position in [0:env.header.moduleNames.size] do
    if fromToolchain[position]! then continue
    let suffix := "/" ++ "/".intercalate (module.components.map (·.toString (escape := false))) ++ ".lean"
    for source in sources.filter (·.path.toString.endsWith suffix) do
      let header ← Source.readHeader source
      Meaning.checkFile env options { module, spec? := input.specs.find? (·.module == module), header } scopes
  let scopes ← scopes.get
  let coerced ← IO.mkRef #[]
  for module in env.header.moduleNames, position in [0:env.header.moduleNames.size] do
    if fromToolchain[position]! then continue
    let some index := env.getModuleIdx? module | throw <| IO.userError s!"{module} is not loaded"
    let instances := (instanceExtension.ext.getModuleEntries env index).filterMap fun
      | .global entry | .scoped _ entry => entry.globalName?
    for name in instances do
      let line? := (declRangeExt.find? (level := .server) env name).map (·.range.pos.line)
      let handWritten := !(name matches .str _ "_sizeOf_inst") && match line? with
        | some line => scopes.instances.any fun (owner, range) => owner == module && range.contains line
        | none => true
      run <| Meaning.checkInstance (owned true) handWritten name
      run do if let some source ← Meaning.coercionSource? name then coerced.modify (·.push source)
  let coerced ← coerced.get
  for data in env.header.moduleData, position in [0:env.header.moduleData.size] do
    if fromToolchain[position]! then continue
    for name in data.constNames do
      run <| Meaning.checkNames (owned false) (owned true) scopes coerced name
  let mut specs : Nat := 0
  let mut theorems : Nat := 0
  for { module, blocks? } in input.specs, position in [0:input.specs.size] do
    let some blocks := blocks? | do
      run <| auditHandWritten fromToolchain module
      continue
    specs := specs + 1
    run <| auditBddWire fromToolchain module blocks
    let some index := env.getModuleIdx? module | throw <| IO.userError s!"{module} is not loaded"
    for name in env.header.moduleData[index.toNat]!.constNames do
      if isPrivateName name || isGeneratedTheorem env name then continue
      let some (.thmInfo info) := env.find? name | continue
      theorems := theorems + 1
      run <| auditBddTheorem module name info.type
      emit "theorem" [("spec", position), ("name", jsonName name)]
  emit "complete" [("specs", specs), ("theorems", theorems)]
  return 0
