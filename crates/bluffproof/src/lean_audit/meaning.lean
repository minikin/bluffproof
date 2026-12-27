
/-! The checks of what the project's text means. They elaborate and run tactics, which need the
simp lemmas and instances of the loaded modules, so this program loads environment extensions. It
runs after the main audit has found no entry that would run project code here, and it can only add
failures. It sees only what the compiled modules export: no local notation, variable or instance of
a file reaches it. -/

private def reject (code : String) (subject : Name) (reason : String) : IO Unit :=
  emit "rejected" [("message", .str s!"{code}:{privateToUserName subject}:{reason}")]

open Lean Meta in
private def wireDeclarationRange (name : Name) : MetaM (Option DeclarationRanges) := do
  for candidate in [name, name.getPrefix, name.getPrefix.getPrefix] do
    if let some ranges ← findDeclarationRanges? candidate then
      return some ranges
  return none

open Lean Meta in
/-- Refuses a machine whose hand-written functions have another type than the generated text around
them expects. An implicit argument or a coercion would not be visible where they are used. -/
private def auditMachine (model : Name) : MetaM Bool := do
  let env ← getEnv
  let named (name : Name) : Expr := mkConst (model ++ name)
  let setup := if env.contains (model ++ `Setup) then #[(`setup, named `Setup)] else #[]
  let arrow (params : Array (Name × Expr)) (result : Expr) : Expr :=
    params.foldr (fun (name, type) body => mkForall name .default type body) result
  let state := (`state, named `State)
  let field? (type command : Name) : Option Expr :=
    match env.find? (model ++ type ++ .mkSimple command.getString!) with
    | some (.ctorInfo info) => if info.numFields == 1 then some info.type.bindingDomain! else none
    | _ => none
  let some (.inductInfo commands) := env.find? (model ++ `Command)
    | reject "INVALID_WIRE" model "the generated type `Command` is missing"; return false
  let mut expected := #[(model ++ `State, mkSort 1), (model ++ `init, arrow setup state.2)]
  for command in commands.ctors do
    let params := setup.push state ++ (field? `Command command).toArray.map ((`args, ·))
    let result := match field? `Result command with
      | some type => mkApp2 (mkConst ``Prod [0, 0]) state.2 type
      | none => state.2
    expected := expected.push (model ++ .mkSimple s!"on{command.getString!.capitalize}", arrow params result)
  if env.contains (model ++ `Step ++ `state) then
    expected := expected.push (model ++ `observe, arrow (setup.push state) (named `Observed))
  for (name, type) in expected do
    let some info := env.find? name
      | reject "INVALID_MODEL" name s!"the model must define it, with the type `{← ppExpr type}`"; return false
    let rec isPlain : Expr → Bool
      | .forallE _ _ body binder => binder.isExplicit && isPlain body
      | _ => true
    unless info.levelParams.isEmpty && isPlain info.type && info.type == type do
      reject "INVALID_MODEL" name s!"its type must be exactly `{← ppExpr type}`, with no other argument"
      return false
  return true

/-- The generated declarations of a machine besides the decoder. The rules and the oracle both rest
on them. -/
private def machineDeclarations : Array Name := #[`step, `runFrom, `evaluate, `Reachable]

open Lean Meta in
private def auditBddWire (fromToolchain : Array Bool) (model : Name) (blocks : Blocks) :
    MetaM Unit := do
  let env ← getEnv
  let wire := model ++ `evalWireJson
  let evaluate := model ++ `evaluate
  let some (.defnInfo wireInfo) := env.find? wire
    | reject "INVALID_WIRE" model "missing evalWireJson definition"
  let own := if blocks.machine then machineDeclarations.map (model ++ ·) else #[]
  let generated := #[(wire, blocks.wire), (model ++ `SpecInput, blocks.types),
    (model ++ `SpecOutput, blocks.types)] ++ own.map ((·, blocks.wire))
  for (name, block) in generated do
    unless (← findDeclarationRanges? name).any (block.contains ·.range.pos.line) do
      reject "INVALID_WIRE" model s!"{name} is not declared in its generated block"
      return
  let signature := (env.find? evaluate).map (·.type)
  let expected := mkForall `input .default (mkConst (model ++ `SpecInput)) (mkConst (model ++ `SpecOutput))
  unless signature.any fun type => type == expected && type.binderInfo == .default do
    reject "INVALID_MODEL" evaluate "its type must be exactly `SpecInput → SpecOutput`, with no other argument"
    return
  if blocks.machine then
    unless ← auditMachine model do return
  -- What a person writes. Everything else that the decoder uses is generated.
  let handWritten := if blocks.machine then (machineFunctions env model).push (model ++ `State) else #[evaluate]
  let mut pending := wireInfo.value.getUsedConstants
  unless pending.contains evaluate do
    reject "INVALID_WIRE" model s!"evalWireJson does not reference {evaluate}"
    return
  let mut seen : Std.HashSet Name := {}
  while let some name := pending.back? do
    pending := pending.pop
    if handWritten.contains name || name == wire || seen.contains name then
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
    -- Lean reuses the `match` of an earlier definition when it has the same form.
    let isShared := blocks.machine && (Match.Extension.getMatcherInfo? env name).isSome
    unless isShared || ranges.any (fun ranges => blocks.types.contains ranges.range.pos.line
        || (blocks.machine && blocks.wire.contains ranges.range.pos.line)) do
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
  /-- Every `open` and the module it stands in. -/
  opens : Array (Name × OpenDecl) := #[]
  /-- The lines of the `instance` commands, by module. -/
  instances : Array (Name × LineRange) := #[]
  /-- The theorems that `theorem` commands of the specs declare, except private ones. -/
  theorems : Array Name := #[]
  /-- The names that the text gives to declarations. -/
  written : NameSet := {}

private def lines (header : Source.Header) (stx : Syntax) : LineRange :=
  let line (position? : Option String.Pos.Raw) := header.input.fileMap.toPosition (position?.getD 0) |>.line
  (line stx.getPos?, line stx.getTailPos?)

/-- The syntax of the name that `declaration` gives, which an instance can leave out. -/
private def declId? (declaration : Syntax) : Option Syntax :=
  if declaration[1].isOfKind ``Parser.Command.declId then some declaration[1]
  else if declaration.isOfKind ``Parser.Command.instance then declaration[3].getArgs[0]?
  else none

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

/-- `command` as an axiom called `copy` that states `signature`. -/
private def asAxiom (command declId signature : Syntax) (copy : Name) : Syntax :=
  mkNode command.getKind #[noModifiers command[0],
    mkNode ``Parser.Command.axiom #[mkAtom "axiom ", rename declId copy, signature]]

/-- What the names in `command` mean, by the place where each one starts: Lean elaborates a copy
under another name and says it. An anonymous name stands for a variable. The copy may fail, for
example because its recursion is one no more. A name that Lean did not reach is then missing. -/
private def meanings (header : Source.Header) (state : Command.State) (command : Syntax) :
    IO (Std.HashMap String.Pos.Raw (Array Name)) := do
  let copy := `«copy of the declaration»
  let declaration := command[1]
  let copied := match declaration.getKind with
    | ``Parser.Command.theorem => asAxiom command declaration[1] declaration[2] copy
    | ``Parser.Command.example =>
      asAxiom command (mkNode ``Parser.Command.declId #[mkIdent copy, mkNullNode]) declaration[1] copy
    | ``Parser.Command.instance =>
      let named := declaration[3].setArgs (declaration[3].getArgs.map (rename · copy))
      mkNode command.getKind #[noModifiers command[0], declaration.setArg 3 named]
    | _ => mkNode command.getKind #[noModifiers command[0], declaration.setArg 1 (rename declaration[1] copy)]
  let context := { fileName := header.input.fileName, fileMap := header.input.fileMap,
                   snap? := none, cancelTk? := none }
  let state := { state with messages := {}, infoState := { enabled := true } }
  let .ok ((), after) ← ((Command.elabCommand copied).run context |>.run state).toBaseIO | return {}
  let mut found := {}
  for tree in after.infoState.substituteLazy.get.trees do
    found := tree.foldInfo (init := found) fun _ info found => match info with
      | .ofTermInfo term => match term.stx, term.stx.getPos? with
        | .ident .., some place =>
          found.insert place ((found.getD place #[]).push (term.expr.getAppFn.constName?.getD .anonymous))
        | _, _ => found
      | _ => found
  return found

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
  match ← elaborate file.header state (asAxiom command declaration[1] declaration[2] copy) with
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

/-- `syntax` with the names that start with `own` starting with `copy`. -/
private partial def renameUses (own copy : Name) (stx : Syntax) : Syntax :=
  match stx with
  | .ident info raw id resolved =>
    if own.isPrefixOf id then .ident info raw (id.replacePrefix own copy) [] else .ident info raw id resolved
  | .node info kind args => .node info kind (args.map (renameUses own copy))
  | other => other

/-- Whether `copy` declares in `env` what `own` does, apart from the name. -/
private partial def isCopy (env : Environment) (options : Options) (own copy : Name) : IO Bool := do
  -- Lean moves a `match` into a definition of its own, or takes an equal one from the same module.
  -- One that `own` has no name for stays, and is compared by what it does.
  let original? (name : Name) : Option Name := do
    guard <| copy.isPrefixOf name
    let name := name.replacePrefix copy own
    guard <| env.contains name
    return name
  let original (expr : Expr) : Expr := expr.replace fun
    | .const name levels => (original? name).map (.const · levels)
    | _ => none
  let same (one other : Option Expr) : IO Bool := match one, other with
    | some one, some other => sameMeaning env options one (original other)
    | none, none => return true
    | _, _ => return false
  let rec go (name : Name) : IO Bool := do
    let some again := env.find? name | return false
    let some compiled := env.find? (name.replacePrefix copy own) | return false
    unless again.levelParams.length == compiled.levelParams.length do return false
    let levels := compiled.levelParams.map mkLevelParam
    unless ← same compiled.type (some (again.instantiateTypeLevelParams levels)) do return false
    match compiled, again with
    | .inductInfo compiled, .inductInfo again =>
      if compiled.ctors.length != again.ctors.length then return false
      again.ctors.allM go
    | .ctorInfo _, .ctorInfo _ => return true
    | .defnInfo info, .defnInfo again =>
      let value := again.value.instantiateLevelParams again.levelParams levels
      unless ← same info.value (some value) do return false
      again.value.getUsedConstants.allM fun used =>
        if (original? used).isSome && used != name then go used else return true
    | _, _ => return false
  go copy

/-- Elaborates a generated declaration of a machine again and compares it with the compiled one. -/
private def checkMachine (file : File) (state : Command.State) (command : Syntax) (name : Name) : IO Unit := do
  let short := name.replacePrefix file.module .anonymous
  let copy := `«copy of the machine»
  let declaration := renameUses short copy (command[1].setArg 1 mkNullNode)
  let declaration := declaration.setArg 1 (rename command[1][1] copy)
  match ← elaborate file.header state (command.setArg 1 declaration) with
  | .error text => reject "INVALID_WIRE" file.module s!"the generated `{short}` does not elaborate on its own: {text}"
  | .ok env =>
    unless ← isCopy env state.scopes.head!.opts name (file.module ++ copy) do
      reject "INVALID_WIRE" file.module s!"the compiled `{short}` differs from its generated text"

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
    (checkNames : Command.State → Syntax → Nat → IO Unit) : IO Unit := do
  let examples ← IO.mkRef 0
  let wires ← IO.mkRef 0
  let machines ← IO.mkRef 0
  -- Private declarations of a file resolve in its own module only.
  let env := env.setMainModule file.module
  let error? ← Source.forCommands file.header env options fun state command => do
    let (_, last) := lines file.header command
    Source.forDeclarations state file.header command fun state command => do
      let state ← openInside file.header state command
      checkNames state command last
      let scope := state.scopes.head!
      let declaration := command[1]
      let kind := declaration.getKind
      let inner := match declId? declaration with
        | some declId => Source.fullName scope declId[0].getId |>.getPrefix
        | none => scope.currNamespace
      if let some declId := declId? declaration then
        scopes.modify fun scopes =>
          { scopes with written := scopes.written.insert (Source.fullName scope declId[0].getId) }
      scopes.modify fun scopes => { scopes with
        namespaces := (prefixes inner ++ scope.openDecls.filterMap fun
          | .simple name _ => some name
          | .explicit .. => none).foldl .insert scopes.namespaces
        opens := scope.openDecls.foldl (init := scopes.opens) fun opens decl =>
          if opens.any (toString · == toString (file.module, decl)) then opens
          else opens.push (file.module, decl) }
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
      let isMachine := [``Parser.Command.definition, ``Parser.Command.inductive].contains kind
      if blocks.machine && isMachine && blocks.wire.contains line then
        let name := Source.fullName scope declaration[1][0].getId
        if machineDeclarations.any (file.module ++ · == name) then
          machines.modify (· + 1)
          checkMachine file state command name
  if let some (line, text) := error? then
    reject "SOURCE" file.module s!"line {line}: {text}"
  if let some { blocks? := some blocks, module } := file.spec? then
    unless (← machines.get) == (if blocks.machine then machineDeclarations.size else 0) do
      reject "INVALID_WIRE" module "the generated block does not hold the machine"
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
  /-- The types of the project that an instance turns into something else, such as a function. -/
  coerced : NameSet

/-- What a reader can take for the meaning of a name: not a theorem, and not what Lean adds. -/
private def Names.isNamed (names : Names) (name : Name) : Bool :=
  -- Every private name counts as internal.
  !((privateToUserName? name).getD name).isInternalDetail && match names.env.find? name with
    | some (.thmInfo _) | some (.recInfo _) | none => false
    | some _ => !isAuxRecursor names.env name && !isNoConfusion names.env name

/-- What `short` means in the namespace `outer` besides `own`: a declaration of Lean, or one of the
project in a namespace further out. `module` is where the text stands. -/
private def Names.others (names : Names) (opens : Array OpenDecl) (module outer short own : Name) :
    Array Name := Id.run do
  let { env, inToolchain, isProject, .. } := names
  let lean (name : Name) : Array Name :=
    let named := (name :: getAliases env name (skipProtected := false)).toArray
    named.filter fun name => inToolchain name && names.isNamed name
  let mut found := #[]
  for space in prefixes outer ++ [.anonymous] do
    let name := space ++ short
    found := found ++ lean name
    found := found ++ #[mkPrivateNameCore module name, name].filter fun name =>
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

/-- The declarations of the project besides `own` that `short` means through one of `opens`. -/
private def Names.opened (names : Names) (opens : Array OpenDecl) (module short own : Name) :
    Array Name :=
  opens.flatMap fun decl =>
    let target? := match decl with
      | .simple space except => if except.contains short then none else some (space ++ short)
      | .explicit id target => if id == short then some target else none
    target?.toArray.flatMap fun name => #[mkPrivateNameCore module name, name].filter fun name =>
      names.isProject name && name != own && names.isNamed name

/-- Whether `type` is the type of a type that holds data, and not of a proposition. -/
private def isDataSort : Expr → Bool
  | .sort level => !level.isZero
  | _ => false

/-- Whether Lean cannot take the name of the type `name` for `other`: `name` is a type of the
project without parameters, and `other` one of Lean that needs an argument, such as `Task α`. In
`x : Task` only the project's can be meant, and `Task Nat` is an error. Lean adds no missing
argument, and only an instance for `Type` could turn one of the two into the other, which
`checkInstance` refuses. A class is refused all the same, because `[Stream]` reads as one. -/
private def Names.differInKind (names : Names) (name other : Name) : Bool :=
  let { env, .. } := names
  let rec needsArgument : Expr → Bool
    | .forallE _ type body binder =>
      (binder.isExplicit && !type.isOptParam && !type.isAutoParam) || needsArgument body
    | _ => false
  names.isProject name && names.inToolchain other && !isClass env name && !isClass env other &&
    (env.find? name).any (isDataSort ·.type) &&
    (env.find? other).any fun info => isDataSort info.type.getForallBody && needsArgument info.type

/-- What the text `short` for the declaration `own` hides, for a reader who knows Lean and has seen
the namespaces further out. -/
private def Names.hidden? (names : Names) (opens : Array OpenDecl) (module outer short own : Name) :
    Option Name :=
  (names.others opens module outer short own).find? (!names.differInKind own ·)

/-- What the name of the theorem `own` means further out. A proof in a statement can decide what the
statement says, as in `type_of% key` or through an implicit argument. -/
private def Names.otherProof? (names : Names) (module outer short own : Name) : Option Name :=
  let found : List Name := (prefixes outer ++ [Name.anonymous]).flatMap fun space =>
    [mkPrivateNameCore module (space ++ short), space ++ short]
  found.find? fun name =>
    name != own && names.env.contains name && (names.isProject name || names.inToolchain name)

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

/-- Where `name` is declared, for a message. -/
private def Names.place (names : Names) (name : Name) : String :=
  let line? := (declRangeExt.find? (level := .server) names.env name).map (·.range.pos.line)
  let module? := (names.env.getModuleIdxFor? name).bind (names.env.header.moduleNames[·.toNat]?)
  match line?, module? with
  | some line, some module => s!"line {line} of {module}: "
  | _, _ => ""

/-- The text for a declaration that hides another one of the same name, and that one. -/
private def Names.hides? (names : Names) (scopes : Scopes) (name : Name) : Option (Name × Name) := do
  let { env, .. } := names
  let user := (privateToUserName? name).getD name
  let module := (env.getModuleIdxFor? name).bind (env.header.moduleNames[·.toNat]?) |>.getD .anonymous
  (prefixes user.getPrefix ++ [Name.anonymous]).findSome? fun (outer : Name) => do
    guard <| outer.isAnonymous || scopes.namespaces.contains outer
    guard <| !names.isProjectType outer
    let short := user.replacePrefix outer .anonymous
    guard <| !(short.isAtomic && isProtected env name)
    let here := scopes.opens.filterMap fun (owner, decl) => if owner == module then some decl else none
    let other ← names.hidden? (scopes.opens.map (·.2)) module outer short name
      <|> (names.opened here module short name)[0]?
    return (short, other)

/-- Refuses a declaration with the name of another one, so that text means something else than a
reader takes it for. The members of a type are the exception: `Money.min` and `a.min b` show which
one is meant. `checkText` finds the text that writes such a name without the type. -/
def Names.checkDeclaration (names : Names) (scopes : Scopes) (name : Name) : MetaM Unit := do
  let { env, .. } := names
  let user := (privateToUserName? name).getD name
  -- What Lean adds to a type, such as `ctorIdx`, has no place in the text.
  unless names.isNamed name && (declRangeExt.find? (level := .server) env name).isSome do return
  -- Lean makes up the names of the other instances.
  if isInstanceCore env name && !scopes.written.contains user then return
  let type := user.getPrefix
  let member := user.replacePrefix type .anonymous
  let isPart := env.isProjectionFn name || (env.find? name) matches some (.ctorInfo _)
  if let some (short, other) := names.hides? scopes name then
    -- Another name for the type changes the names of its constructors and fields too.
    let types := #[type, name.getPrefix].filter fun type => isPart && names.isProjectType type
    if types.any (names.hides? scopes · |>.isSome) then return
    let fix := if let some type := types[0]? then
        s!"Rename the type, for example `{type.getString!}State`, or this part of it"
      else if (env.find? name).any (fun (info : ConstantInfo) => isDataSort info.type.getForallBody) then
        s!"Rename it, for example `{short.getString!}State`"
      else s!"Give it a name of its own, or make it a member of a type and write the type wherever you use it, as in `Money.{short.getString!}`"
    reject "NAME" name s!"{names.place name}the text `{short}` means this declaration and hides {names.owner other}. {fix}"
    return
  let isFunction := (env.find? name) matches some (.defnInfo _) && !env.isProjectionFn name
  if isFunction && names.isProjectType type then
    for behind in names.behind type do
      let other := behind ++ member
      if other != name && (names.inToolchain other || names.isProject other) && names.isNamed other then
        reject "NAME" name s!"{names.place name}after a value of `{type}`, `.{member}` means this declaration and hides {names.owner other}. Give it a name of its own"
        return

/-- The nodes in `stx` that name a field or an argument, or declare the name. -/
private def isLabel (stx : Syntax) : Bool :=
  [``Parser.Command.declId, ``Parser.Term.structInstLVal, ``Parser.Command.structSimpleBinder,
    ``Parser.Command.ctor, ``Parser.Termination.suffix,
    -- `.min` means the member of the type that Lean expects there, whatever the namespace.
    ``Parser.Term.dotIdent].contains stx.getKind

/-- The names that `stx` writes, with their places. -/
private partial def namesIn (stx : Syntax) (found : Array Syntax := #[]) : Array Syntax :=
  if stx.isIdent then found.push stx
  else if isLabel stx then
    -- The type and the default value of a field or a constructor are text.
    if stx.isOfKind ``Parser.Command.structSimpleBinder || stx.isOfKind ``Parser.Command.ctor then
      stx.getArgs.foldl (init := found) fun found arg => if arg.isIdent then found else namesIn arg found
    else found
  else if stx.isOfKind ``Parser.Term.namedArgument then namesIn stx[3] found
  -- In `(a.f).min b` and `a |>.min b` the type of the value decides what `min` means.
  else if [``Parser.Term.proj, ``Parser.Term.pipeProj].contains stx.getKind then
    stx.getArgs.toList.zipIdx.foldl (init := found) fun found (arg, index) =>
      if index == 2 && arg.isIdent then found else namesIn arg found
  else stx.getArgs.foldl (fun found arg => namesIn arg found) found

/-- The names of the functions that `where` and `let rec` declare in `stx`. -/
private partial def localFunctions (stx : Syntax) (found : Array Syntax := #[]) : Array Syntax :=
  let found := if stx.isOfKind ``Parser.Term.letRecDecl then
      found ++ ((stx.find? fun part => part.isIdent && !part.getId.isAnonymous).toArray)
    else found
  stx.getArgs.foldl (fun found arg => localFunctions arg found) found

/-- Refuses text that names a member of a type without the type, where the same text also names
something else, and a local function with the name of another one. In a theorem and an example only
the statement counts. `last` is the last line of the command, which can be a `mutual` block. -/
def Names.checkText (names : Names) (file : File) (state : Command.State) (command : Syntax)
    (last : Nat) : IO Unit := do
  let scope := state.scopes.head!
  let opens := scope.openDecls.toArray
  let declaration := command[1]
  let isProof := [``Parser.Command.theorem, ``Parser.Command.example].contains declaration.getKind
  let text := if declaration.isOfKind ``Parser.Command.theorem then declaration[2]
    else if isProof then declaration[1] else declaration
  let own? := (declId? declaration).map fun declId => Source.fullName scope declId[0].getId
  let own := own?.getD .anonymous
  let at_ (stx : Syntax) : String := s!"line {(lines file.header stx).1} of {file.module}"
  if isProof then
    if let some found := text.find? fun part => [``Parser.Term.letI, ``Parser.Term.haveI].contains part.getKind then
      reject "INSTANCE" own s!"{at_ found} writes `{found[0].getAtomVal}` in a statement. The instance it makes can change what the rest means. State the theorem without it"
      return
  else if own.isInternalDetail then
    reject "NAME" own s!"{at_ declaration}: Lean gives names such as `{own.getString!}` to what it adds itself. Give it a name that starts with a letter and says what it is"
    return
  -- Lean reads the text of `def Money.half` as if it stood in `namespace Money`.
  let inner := own?.elim scope.currNamespace (·.getPrefix)
  for ident in localFunctions text do
    let name := ident.getId.eraseMacroScopes
    if let some other := (names.others opens file.module inner name (own ++ name)
        ++ names.opened opens file.module name (own ++ name))[0]? then
      reject "NAME" (own ++ name) s!"{at_ ident}: the text `{name}` means this local function and hides {names.owner other}. Give it a name of its own"
      return
  -- What stands further down did not exist yet when Lean read this text.
  let isLater (name : Name) : Bool :=
    let module? := (names.env.getModuleIdxFor? name).bind (names.env.header.moduleNames[·.toNat]?)
    module? == some file.module &&
      (declRangeExt.find? (level := .server) names.env name).any (·.range.pos.line > last)
  let mut suspects := #[]
  for ident in namesIn text do
    let id := ident.getId.eraseMacroScopes
    if (`_root_).isPrefixOf id then continue
    -- In a `mutual` block Lean may leave out the end of the prefix.
    let spaces := prefixes inner ++ [scope.currNamespace]
    let results := spaces.flatMap (ResolveName.resolveGlobalName state.env scope.opts · scope.openDecls id)
    for (found, fields) in results do
      let user := privateToUserName found
      let short := fields.foldl (fun id _ => id.getPrefix) id
      if names.inToolchain found then
        -- `Task.pure` stays Lean's when the project has a type `Task` without that member.
        let types := (prefixes short.getPrefix).flatMap fun type =>
          (spaces.flatMap (ResolveName.resolveGlobalName state.env scope.opts · scope.openDecls type)).filterMap
            fun (type, fields) => if fields.isEmpty && names.isProjectType type then some type else none
        if let some type := types.find? (!isLater ·) then
          reject "NAME" own s!"{at_ ident} writes `{short}`, which means {names.owner found}, although `{privateToUserName type}` is a type of the project. Rename the type, for example `{type.getString!}State`"
          return
      let isProof := names.env.find? found matches some (.thmInfo _)
      unless names.isProject found && (isProof || names.isNamed found) && !isLater found do continue
      let outer := short.components.foldl (fun name _ => name.getPrefix) user
      if isProof then
        if let some other := names.otherProof? file.module outer short found then
          suspects := suspects.push (ident, found, short, other)
        continue
      -- `checkDeclaration` covers the other declarations of a namespace that is no type.
      let hidden? := if names.isProjectType outer then names.hidden? opens file.module outer short found
        else none
      if let some other := hidden? <|> (names.opened opens file.module short found)[0]? then
        suspects := suspects.push (ident, found, short, other)
  if suspects.isEmpty then return
  let meanings ← meanings file.header state command
  for (ident, found, short, other) in suspects do
    let meant := (ident.getPos?.bind (meanings[·]?)).getD #[found]
    unless meant.contains found do continue
    let user := privateToUserName found
    let member := user.replacePrefix user.getPrefix .anonymous
    let isProof := names.env.find? found matches some (.thmInfo _)
    let fix := match user.getPrefix with
      | .str _ space =>
        let known := if names.isProjectType user.getPrefix && !isProof then s!", or `.{member}` where its type is known" else ""
        let full := Name.mkSimple space ++ member
        if full == short then s!"`_root_.{user}`" else s!"`{full}`{known}"
      | _ => s!"`_root_.{user}`"
    reject "NAME" found s!"{at_ ident} writes `{short}`, which means this declaration and not {names.owner other}. Write {fix}"
    return

/-- The instances that the module at `index` declares. -/
def instancesOf (env : Environment) (index : ModuleIdx) : Array Name :=
  (instanceExtension.ext.getModuleEntries env index).filterMap fun
    | .global entry | .scoped _ entry => entry.globalName?

/-- Whether the instance `info` turns values of one type into values of another. -/
def isCoercion (info : ConstantInfo) : Bool :=
  match info.type.getForallBody.getAppFn.constName? with
  | some (.str .anonymous cls) => cls.startsWith "Coe"
  | _ => false

/-- What Lean unfolds a type to, as far as that shows whether its values are functions. -/
private partial def Names.isDataType (names : Names) (type : Expr) : Bool :=
  match type.consumeMData with
  | .forallE .. | .sort _ => false
  | type => match type.getAppFn with
    | .const name levels => !names.coerced.contains name && match names.env.find? name with
      | some (.defnInfo info) =>
        names.isDataType ((info.value.instantiateLevelParams info.levelParams levels).beta type.getAppArgs)
      | some (.inductInfo _) => true
      | _ => false
    | _ => true

/-- Refuses a variable with the name of a value, a type or an operator of Lean, such as
`(true : Bool)`, and an instance argument that changes what ordinary text means. A variable such as
`(min : Nat)` is fine, because it cannot stand where the function `min` does. -/
def Names.checkBinders (names : Names) (scopes : Scopes) (name : Name) : MetaM Unit := do
  let { env, .. } := names
  let info ← getConstInfo name
  unless names.isNamed name || info matches .thmInfo _ do return
  unless (declRangeExt.find? (level := .server) env name).isSome do return
  let space := ((privateToUserName? name).getD name).getPrefix
  let module := (env.getModuleIdxFor? name).bind (env.header.moduleNames[·.toNat]?) |>.getD .anonymous
  let opens := scopes.opens.filterMap fun (owner, decl) => if owner == module then some decl else none
  let found ← IO.mkRef false
  let visit (expr : Expr) : MetaM Unit := do
    let (binder, type, body) ← match expr with
      | .lam binder type body _ | .forallE binder type body _ | .letE binder type _ body _ => pure (binder, type, body)
      | _ => return
    unless body.hasLooseBVar 0 && !(← found.get) do return
    if !binder.hasMacroScopes && binder.isAtomic then
      for other in names.others opens module space binder name ++ names.opened opens module binder name do
        let isValue := match env.find? other with
          | some (.ctorInfo _) | some (.inductInfo _) => true
          | some info => names.isProject other && names.isDataType info.type
          | none => false
        if isValue || !names.isDataType type then
          reject "NAME" name s!"{names.place name}its variable `{binder}` hides {names.owner other}. Give it another name"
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
  let rawFiles ← IO.ofExcept do (← json.getObjVal? "files").getArr?
  let sources ← IO.ofExcept do
    (← Source.readFiles json).zip rawFiles |>.mapM fun (source, raw) => do
      let module? ← match raw.getObjValD "module" with
        | .null => pure none
        | value => some <$> readName value
      return (source, module?)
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
  let mut coerced : NameSet := {}
  for module in env.header.moduleNames, position in [0:env.header.moduleNames.size] do
    if fromToolchain[position]! then continue
    let some index := env.getModuleIdx? module | continue
    for name in Meaning.instancesOf env index do
      let some info := env.find? name | continue
      if Meaning.isCoercion info then
        coerced := (info.type.getUsedConstants.filter (owned true)).foldl .insert coerced
  let table : Meaning.Names := { env, inToolchain := owned false, isProject := owned true, coerced }
  let scopes ← IO.mkRef ({} : Meaning.Scopes)
  for module in env.header.moduleNames, position in [0:env.header.moduleNames.size] do
    if fromToolchain[position]! then continue
    let matched := sources.filterMap fun (source, module?) =>
      if module? == some module then some source else none
    let #[source] := matched
      | throw <| IO.userError s!"expected one source file for {module}, found {matched.size}"
    let header ← Source.readHeader source
    let file := { module, spec? := input.specs.find? (·.module == module), header }
    Meaning.checkFile env options file scopes (table.checkText file)
  let scopes ← scopes.get
  for module in env.header.moduleNames, position in [0:env.header.moduleNames.size] do
    if fromToolchain[position]! then continue
    let some index := env.getModuleIdx? module | throw <| IO.userError s!"{module} is not loaded"
    for name in Meaning.instancesOf env index do
      let line? := (declRangeExt.find? (level := .server) env name).map (·.range.pos.line)
      let handWritten := !(name matches .str _ "_sizeOf_inst") && match line? with
        | some line => scopes.instances.any fun (owner, range) => owner == module && range.contains line
        | none => true
      run <| Meaning.checkInstance (owned true) handWritten name
    for name in env.header.moduleData[index.toNat]!.constNames do
      run <| table.checkDeclaration scopes name
      run <| table.checkBinders scopes name
  let mut specs : Nat := 0
  let mut theorems : Nat := 0
  for { module, blocks? } in input.specs, position in [0:input.specs.size] do
    let some blocks := blocks? | do
      run <| auditHandWritten fromToolchain module
      continue
    specs := specs + 1
    run <| auditBddWire fromToolchain module blocks
    let some index := env.getModuleIdx? module | throw <| IO.userError s!"{module} is not loaded"
    let stated := scopes.theorems.filterMap fun name => do
      guard (env.getModuleIdxFor? name == some index)
      let .thmInfo info ← env.find? name | none
      return (name, info.type)
    -- The declarations about an arbitrary model serve all theorems of a spec.
    run <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
      let some context ← Vacuity.Context.new module (owned true) blocks.machine
        | reject "INVALID_MODEL" (module ++ `evaluate) "no arbitrary function can take its place, so the theorems cannot be checked"
      for (name, type) in stated do context.checkTheorem name type
      context.checkRules blocks.rules
    for (name, _) in stated do
      theorems := theorems + 1
      emit "theorem" [("spec", position), ("name", jsonName name)]
  emit "complete" [("specs", specs), ("theorems", theorems)]
  return 0
