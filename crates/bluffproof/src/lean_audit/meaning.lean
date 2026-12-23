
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
  emit "rejected" [("message", .str s!"{code}:{privateToUserName subject}:{reason}")]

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
  /-- The theorems that `theorem` commands of the specs declare, except private ones. -/
  theorems : Array Name := #[]

private def lines (header : Source.Header) (stx : Syntax) : LineRange :=
  let line (position? : Option String.Pos.Raw) := header.input.fileMap.toPosition (position?.getD 0) |>.line
  (line stx.getPos?, line stx.getTailPos?)

/-- `declId` with the last part of its name replaced, so that it stands in the same namespace. -/
private def rename (declId : Syntax) (name : Name) : Syntax :=
  declId.setArg 0 (mkIdentFrom declId[0] (declId[0].getId.getPrefix ++ name))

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

/-- The compiled name of the theorem that `command` declares. -/
private def declaredTheorem? (file : File) (state : Command.State) (command : Syntax) : Option Name :=
  let name := Source.fullName state.scopes.head! command[1][1][0].getId
  let isOwn := (state.env.getModuleIdxFor? name).any fun index =>
    state.env.header.moduleNames[index.toNat]? == some file.module
  let declared := if isOwn then name else mkPrivateNameCore file.module name
  if state.env.contains declared then some declared else none

/-- Elaborates the statement of a theorem again and compares it with the compiled one. -/
private def checkStatement (file : File) (state : Command.State) (command : Syntax) : IO Unit := do
  let scope := state.scopes.head!
  let declaration := command[1]
  let name := Source.fullName scope declaration[1][0].getId
  let some info := (declaredTheorem? file state command).bind state.env.find?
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

private def prefixes : Name → List Name
  | .anonymous => []
  | .str parent part => .str parent part :: prefixes parent
  | .num parent part => .num parent part :: prefixes parent

/-- `state` with everything open that an `open ... in` inside `command` opens. -/
private partial def openInside (header : Source.Header) (state : Command.State) (command : Syntax) :
    IO Command.State := do
  let opens := [``Parser.Command.openSimple, ``Parser.Command.openOnly, ``Parser.Command.openHiding]
  if opens.contains command.getKind then
    Source.enterScope header.input state (mkNode ``Parser.Command.open #[mkAtom "open", command])
  else command.getArgs.foldlM (openInside header) state

/-- Reads a file, runs the checks of a spec and collects the scopes. -/
def checkFile (env : Environment) (options : Options) (file : File) (scopes : IO.Ref Scopes)
    (checkNames : Command.State → Syntax → IO Unit) : IO Unit := do
  let examples ← IO.mkRef 0
  let wires ← IO.mkRef 0
  -- Private declarations of a file resolve in its own module only.
  let env := env.setMainModule file.module
  let error? ← Source.forCommands file.header env options fun state command => do
    Source.forDeclarations state file.header command fun state command => do
      let state ← openInside file.header state command
      checkNames state command
      let scope := state.scopes.head!
      let declaration := command[1]
      let kind := declaration.getKind
      let inner := if declaration[1].isOfKind ``Parser.Command.declId then
          Source.fullName scope declaration[1][0].getId |>.getPrefix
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
      if kind == ``Parser.Command.theorem then
        checkStatement file state command
        unless Source.isPrivate command do
          if let some name := declaredTheorem? file state command then
            scopes.modify fun scopes => { scopes with theorems := scopes.theorems.push name }
      let some blocks := spec.blocks? | return
      let (line, _) := lines file.header declaration
      if kind == ``Parser.Command.example && blocks.examples.contains line then
        examples.modify (· + 1)
        checkExample file state command
      if kind == ``Parser.Command.definition && blocks.wire.contains line
          && Source.fullName scope declaration[1][0].getId == file.module ++ `evalWireJson then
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

/-- The arguments of a class application that decide which instance Lean finds. -/
private def inputArgs (goal : Expr) : MetaM (Array Expr) := do
  let outputs := (goal.getAppFn.constName?.bind (getOutParamPositions? (← getEnv))).getD #[]
  return goal.getAppArgs.zipIdx.filterMap fun (arg, position) =>
    if outputs.contains position then none else some arg

/-- `goal` and the classes that an instance of it also is one of, through `extends`. An
abbreviation of a class is that class. -/
private partial def withParents (goal : Expr) : MetaM (Array Expr) := do
  let goal ← whnfR goal
  let env ← getEnv
  let .const cls levels := goal.getAppFn | return #[]
  unless isClass env cls && isStructure env cls do return #[goal]
  let mut found := #[goal]
  for parent in getStructureParentInfo env cls do
    unless isClass env parent.structName do continue
    let some info := env.find? parent.projFn | continue
    let type ← instantiateForall (info.instantiateTypeLevelParams levels) goal.getAppArgs
    let .forallE _ _ body _ := type | continue
    found := found ++ (← withLocalDeclD `self goal fun self => withParents (body.instantiate1 self))
  return found

/-- The class among `goal` and its parents that gives ordinary text another meaning, because it
is a class of Lean and `owns` accepts none of its arguments. -/
private def changesText? (isProject : Name → Bool) (owns : Expr → MetaM Bool) (goal : Expr) :
    MetaM (Option Expr) := do
  for goal in ← withParents goal do
    let some cls := goal.getAppFn.constName? | continue
    if isProject cls || (← carriesProof goal) then continue
    unless ← (← inputArgs goal).anyM owns do return some goal
  return none

def checkInstance (isProject : Name → Bool) (handWritten : Bool) (name : Name) :
    MetaM Unit := do
  let info ← getConstInfo name
  -- `extends` makes an instance of the parent out of each one of the class, so what counts is
  -- which instances of the class there are.
  if ((← getEnv).getProjectionFnInfo? name).any (·.fromClass) then return
  forallTelescopeReducing info.type fun params goal => do
    if let some goal ← changesText? isProject (namesProjectType isProject) goal then
      reject "INSTANCE" name s!"it is for `{← ppExpr goal}`, which names no type of the project, so it changes what ordinary text such as a number or an operator means. Define a type of your own, or a function"
      return
    unless handWritten do return
    for goal in ← withParents goal do
      if ← carriesProof goal then continue
      let found? ← withoutModifyingEnv do
        modifyEnv fun env => instanceExtension.modifyState env (·.eraseCore name)
        try synthInstance? goal catch _ => pure none
      let some found := found? | continue
      let own := mkAppN (.const name (info.levelParams.map mkLevelParam)) params
      let own? ← try synthesized own goal catch _ => pure none
      unless ← (try own?.elim (pure false) (isDefEq · found) catch _ => pure false) do
        reject "INSTANCE" name s!"`{← ppExpr goal}` already has the instance `{← ppExpr found}`, so this one changes what the same text means. Remove one of them, for example from a `deriving` clause"
        return
where
  /-- The instance of `goal` that `own` gives, itself or through its parents. -/
  synthesized (own goal : Expr) : MetaM (Option Expr) := do
    if ← isDefEq (← inferType own) goal then return some own
    withLetDecl `own (← inferType own) own fun instance_ => do
      let some found ← withNewLocalInstances #[instance_] 0 (synthInstance? goal) | return none
      return some (← instantiateMVars (found.replaceFVar instance_ own))

/-! ## Names -/

private def isType (info : ConstantInfo) : Bool := info.type.getForallBody.isSort

/-- The constants of the toolchain and of the project. -/
structure Names where
  env : Environment
  inToolchain : Name → Bool
  isProject : Name → Bool

/-- What a reader can take for the meaning of a name: not a theorem, and not what Lean adds. -/
private def Names.isNamed (names : Names) (name : Name) : Bool :=
  -- Every private name counts as internal.
  !((privateToUserName? name).getD name).isInternalDetail && match names.env.find? name with
    | some (.thmInfo _) | some (.recInfo _) | none => false
    | some _ => !isAuxRecursor names.env name && !isNoConfusion names.env name

/-- What `short` means in the namespace `outer` besides `own`: a declaration of Lean, or one of the
project in a namespace further out. -/
private def Names.others (names : Names) (opens : Array OpenDecl) (outer short own : Name) : Array Name := Id.run do
  let { env, inToolchain, isProject } := names
  let lean (name : Name) : Array Name :=
    let named := (name :: getAliases env name (skipProtected := false)).toArray
    named.filter fun name => inToolchain name && names.isNamed name
  let mut found := #[]
  for space in outer :: outer :: prefixes outer.getPrefix ++ [.anonymous] do
    let name := space ++ short
    found := found ++ lean name
    let privates := (env.getModuleIdxFor? own).toArray.map fun index =>
      mkPrivateNameCore env.header.moduleNames[index.toNat]! name
    found := found ++ (privates.push name).filter fun name =>
      isProject name && name != own && names.isNamed name
  for decl in opens do
    match decl with
    | .simple space except =>
      unless except.contains short do found := found ++ lean (space ++ short)
    | .explicit id target => if id == short then found := found ++ lean target
  -- `true.and` reads as the function `and` of `true`.
  let rec values : Name → Array Name
    | .str parent@(.str ..) _ =>
      (lean parent).filter (fun name => !(env.find? name).any isType) ++ values parent
    | _ => #[]
  return found ++ values short

/-- Whether `space` is a type of the project, so that its members are written with the name of the
type or after a value of it. -/
private def Names.isProjectType (names : Names) (space : Name) : Bool :=
  names.isProject space && (names.env.find? space).any isType

private def Names.owner (names : Names) (name : Name) : String :=
  if names.inToolchain name then s!"`{name}` of Lean" else s!"`{privateToUserName name}`"

/-- The types whose members Lean also finds after a value of `type`: what a definition stands for and
the parents of a structure. -/
private partial def Names.behind (names : Names) (type : Name) : Array Name :=
  match names.env.find? type with
  | some (.defnInfo info) =>
    match info.value.getLambdaBody.consumeMData.getAppFn with
    | .const next _ => #[next] ++ names.behind next
    | .forallE .. => #[`Function]
    | _ => #[]
  | some (.inductInfo _) => (getStructureParentInfo names.env type).flatMap fun parent =>
    #[parent.structName] ++ names.behind parent.structName
  | _ => #[]

/-- Refuses a declaration with the name of another one, so that text means something else than a
reader takes it for. The members of a type are the exception: `Money.min` and `a.min b` show which
one is meant. `checkText` finds the text that writes such a name without the type. -/
def Names.checkDeclaration (names : Names) (scopes : Scopes) (name : Name) : MetaM Unit := do
  let { env, .. } := names
  let user := (privateToUserName? name).getD name
  -- What Lean adds to a type, such as `ctorIdx`, has no place in the text.
  unless names.isNamed name && (declRangeExt.find? (level := .server) env name).isSome do return
  for outer in prefixes user.getPrefix ++ [.anonymous] do
    unless outer.isAnonymous || scopes.namespaces.contains outer do continue
    if names.isProjectType outer then continue
    let short := user.replacePrefix outer .anonymous
    if short.isAtomic && isProtected env name then continue
    if let some other := (names.others scopes.opens outer short name)[0]? then
      reject "NAME" name s!"the text `{short}` means this declaration and hides {names.owner other}. Give it a name of its own, or make it a member of a type, as in `def Money.{short.getString!}`"
      return
  let type := user.getPrefix
  let member := user.replacePrefix type .anonymous
  let isFunction := (env.find? name) matches some (.defnInfo _) && !env.isProjectionFn name
  if isFunction && names.isProjectType type then
    for behind in names.behind type do
      let other := behind ++ member
      if other != name && (names.inToolchain other || names.isProject other) && names.isNamed other then
        reject "NAME" name s!"after a value of `{type}`, `.{member}` means this declaration and hides {names.owner other}. Give it a name of its own"
        return

/-- The nodes in `stx` that name a field or an argument, or declare the name. -/
private def isLabel (stx : Syntax) : Bool :=
  [``Parser.Command.declId, ``Parser.Term.structInstLVal, ``Parser.Command.structSimpleBinder,
    ``Parser.Command.ctor, ``Parser.Termination.suffix].contains stx.getKind

/-- The names that `stx` writes, with their places. -/
private partial def namesIn (stx : Syntax) (found : Array Syntax := #[]) : Array Syntax :=
  if stx.isIdent then found.push stx
  else if isLabel stx then
    -- The type and the default value of a field or a constructor are text.
    if stx.isOfKind ``Parser.Command.structSimpleBinder || stx.isOfKind ``Parser.Command.ctor then
      stx.getArgs.foldl (init := found) fun found arg => if arg.isIdent then found else namesIn arg found
    else found
  else if stx.isOfKind ``Parser.Term.namedArgument then namesIn stx[3] found
  else stx.getArgs.foldl (fun found arg => namesIn arg found) found

/-- The arguments a declaration names before its colon. -/
private partial def parameters (stx : Syntax) (found : Array Syntax := #[]) : Array Syntax :=
  if [``Parser.Term.explicitBinder, ``Parser.Term.implicitBinder, ``Parser.Term.strictImplicitBinder].contains stx.getKind then
    found ++ stx[1].getArgs.filter (·.isIdent)
  else stx.getArgs.foldl (fun found arg => parameters arg found) found

/-- The names of the functions that `where` and `let rec` declare in `stx`. -/
private partial def localFunctions (stx : Syntax) (found : Array Syntax := #[]) : Array Syntax :=
  let found := if stx.isOfKind ``Parser.Term.letRecDecl then
      found ++ ((stx.find? fun part => part.isIdent && !part.getId.isAnonymous).toArray)
    else found
  stx.getArgs.foldl (fun found arg => localFunctions arg found) found

/-- Every constant that the compiled declaration `name` and what Lean derives from it mention. -/
private def Names.usedBy (names : Names) (module name : Name) : NameSet := Id.run do
  let some index := names.env.getModuleIdx? module | return {}
  let mut used := {}
  let data := names.env.header.moduleData[index.toNat]!
  for const in data.constNames, info in data.constants do
    if name.isPrefixOf (privateToUserName const) then
      used := (info.type.getUsedConstants ++ (info.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)).foldl .insert used
  return used

/-- Refuses text that names a member of a type without the type, where the same text also names
something else. In a theorem and an example only the statement counts. -/
def Names.checkText (names : Names) (file : File) (state : Command.State) (command : Syntax) :
    IO Unit := do
  let scope := state.scopes.head!
  let declaration := command[1]
  let isProof := [``Parser.Command.theorem, ``Parser.Command.example].contains declaration.getKind
  let text := if declaration.isOfKind ``Parser.Command.theorem then declaration[2]
    else if isProof then declaration[1] else declaration
  let own? := if declaration[1].isOfKind ``Parser.Command.declId then
      some (Source.fullName scope declaration[1][0].getId) else none
  let own := own?.getD .anonymous
  let bound := parameters text
  let used? := if isProof then none else own?.map (names.usedBy file.module)
  if isProof then
    if let some found := text.find? fun part => [``Parser.Term.letI, ``Parser.Term.haveI].contains part.getKind then
      reject "INSTANCE" own s!"line {(lines file.header found).1} of {file.module} writes `{found[0].getAtomVal}` in a statement. The instance it makes can change what the rest means. State the theorem without it"
      return
  for ident in localFunctions text do
    if let some other := (names.others #[] .anonymous ident.getId.eraseMacroScopes .anonymous)[0]? then
      reject "NAME" (own ++ ident.getId) s!"the text `{ident.getId}` means this local function and hides {names.owner other}. Give it a name of its own"
      return
  for ident in namesIn text do
    let id := ident.getId.eraseMacroScopes
    if (`_root_).isPrefixOf id then continue
    if bound.any fun param => param.getId == id && param.getPos?.getD 0 < ident.getPos?.getD 0 then continue
    for (found, fields) in ResolveName.resolveGlobalName state.env scope.opts scope.currNamespace scope.openDecls id do
      let user := privateToUserName found
      unless names.isProject found && names.isNamed found && user != own do continue
      if used?.any (!·.contains found) then continue
      let short := fields.foldl (fun id _ => id.getPrefix) id
      let outer := short.components.foldl (fun name _ => name.getPrefix) user
      -- `checkDeclaration` covers every other namespace.
      unless names.isProjectType outer do continue
      if let some other := (names.others scope.openDecls.toArray outer short found)[0]? then
        reject "NAME" found s!"line {(lines file.header ident).1} of {file.module} writes `{short}`, which means this declaration and not {names.owner other}. Write `{user.getPrefix.getString!}.{user.getString!}`, or `.{user.getString!}` where its type is known"
        return

/-- What Lean unfolds a type to, as far as that shows whether its values are functions. -/
private partial def isDataType (env : Environment) (type : Expr) : Bool :=
  match type.consumeMData with
  | .forallE .. | .sort _ => false
  | type => match type.getAppFn with
    | .const name levels => match env.find? name with
      | some (.defnInfo info) =>
        isDataType env ((info.value.instantiateLevelParams info.levelParams levels).beta type.getAppArgs)
      | some (.inductInfo _) => true
      | _ => false
    | _ => true

/-- Refuses a variable with the name of a value, a type or an operator of Lean, such as
`(true : Bool)`, and an instance argument that changes what ordinary text means. A variable such as
`(min : Nat)` is fine, because it cannot stand where the function `min` does. -/
def Names.checkBinders (names : Names) (name : Name) : MetaM Unit := do
  let { env, .. } := names
  let info ← getConstInfo name
  unless names.isNamed name || info matches .thmInfo _ do return
  unless (declRangeExt.find? (level := .server) env name).isSome do return
  let space := ((privateToUserName? name).getD name).getPrefix
  let found ← IO.mkRef false
  let visit (expr : Expr) : MetaM Unit := do
    let (binder, type, body) ← match expr with
      | .lam binder type body _ | .forallE binder type body _ | .letE binder type _ body _ => pure (binder, type, body)
      | _ => return
    unless body.hasLooseBVar 0 && !(← found.get) do return
    if !binder.hasMacroScopes && binder.isAtomic then
      for other in names.others #[] space binder name do
        let isValue := names.inToolchain other && match env.find? other with
          | some (.ctorInfo _) | some (.inductInfo _) => true
          | _ => false
        if isValue || !isDataType env type then
          reject "NAME" name s!"its variable `{binder}` hides {names.owner other}. Give it another name"
          found.set true
          return
    if (← isClass? type).isSome then
      let owns (arg : Expr) : MetaM Bool := do
        if ← namesProjectType names.isProject arg then return true
        (collectFVars {} arg).fvarIds.anyM fun var => do return (← var.getType).getForallBody.isSort
      if let some goal ← changesText? names.isProject owns type then
        reject "INSTANCE" name s!"it takes or makes an instance of `{← ppExpr goal}`, which names no type of the project, so it changes what ordinary text such as a number or an operator means there. Leave it out"
        found.set true
  forEachExpr info.type visit
  if let .defnInfo info := info then forEachExpr info.value visit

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
  let table : Meaning.Names := { env, inToolchain := owned false, isProject := owned true }
  let scopes ← IO.mkRef ({} : Meaning.Scopes)
  for module in env.header.moduleNames, position in [0:env.header.moduleNames.size] do
    if fromToolchain[position]! then continue
    let suffix := "/" ++ "/".intercalate (module.components.map (·.toString (escape := false))) ++ ".lean"
    for source in sources.filter (·.path.toString.endsWith suffix) do
      let header ← Source.readHeader source
      let file := { module, spec? := input.specs.find? (·.module == module), header }
      Meaning.checkFile env options file scopes (table.checkText file)
  let scopes ← scopes.get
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
    for name in env.header.moduleData[index.toNat]!.constNames do
      run <| table.checkDeclaration scopes name
      run <| table.checkBinders name
  let mut specs : Nat := 0
  let mut theorems : Nat := 0
  for { module, blocks? } in input.specs, position in [0:input.specs.size] do
    let some blocks := blocks? | do
      run <| auditHandWritten fromToolchain module
      continue
    specs := specs + 1
    run <| auditBddWire fromToolchain module blocks
    let some index := env.getModuleIdx? module | throw <| IO.userError s!"{module} is not loaded"
    for name in scopes.theorems do
      unless env.getModuleIdxFor? name == some index do continue
      let some (.thmInfo info) := env.find? name | continue
      theorems := theorems + 1
      run <| auditBddTheorem module name info.type
      emit "theorem" [("spec", position), ("name", jsonName name)]
  emit "complete" [("specs", specs), ("theorems", theorems)]
  return 0
