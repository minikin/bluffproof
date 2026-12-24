
/-! The main audit. No code of a loaded module runs here: `loadExts := false` keeps Lean from
evaluating the declarations that attributes and `initialize` register. -/

private def isInductiveCtorIdxPair (env : Environment) (idx implementation : Name) : Bool :=
  match idx with
  | .str ind "ctorIdx" =>
    implementation == .str idx "_impl" && match env.find? ind with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

/-- Lean compiles a recursive definition from `f._unsafe_rec`, which it adds itself and marks
partial. A project that declares that name by hand replaces the compiled code of `f`. -/
private def isGeneratedRecursion (env : Environment) (name : Name) : Bool :=
  match name, env.find? name with
  | .str base "_unsafe_rec", some (.defnInfo info) => info.safety matches .partial && env.contains base
  | _, _ => false

/-- The compiler looks these names up, or adds them itself, when it compiles the declaration they
extend. It keeps its own out of `constNames`. -/
private def reservedSuffixes : List String :=
  ["_unsafe_rec", "_impl", "_redArg", "_boxed", "_override", "_closed", "_lam", "_elam", "_spec", "_at_"]

private def hasReservedSuffix (name : Name) : Bool :=
  (privateToUserName? name |>.getD name).components.any fun
    | .str _ part => reservedSuffixes.any (·.isPrefixOf part)
    | _ => false

/-- Whether `name` is the function that Lean derives to compare two values of a type with many
constructors. Lean makes it again here, and the type and the value have to be the same. -/
private def isSameCtorMatch (env : Environment) (name : Name) : IO Bool := do
  let .str type "match_on_same_ctor" := name.eraseMacroScopes | return false
  let some (.inductInfo _) := env.find? type | return false
  let again := `bluffproof ++ type
  let part := `het
  let made ← try
      let make : MetaM Environment := do
        mkCasesOnSameCtor again type
        getEnv
      let (made, _, _) ← make.toIO { fileName := "", fileMap := default } { env }
      pure made
    catch _ => return false
  return [(name, again), (name ++ part, again ++ part)].all fun (found, again_) =>
    match env.find? found, made.find? again_ with
    | some (.defnInfo found), some (.defnInfo made) =>
      let value := made.value.replace fun
        | .const used levels => if used == again ++ part then some (.const (name ++ part) levels) else none
        | _ => none
      found.levelParams == made.levelParams && found.type == made.type && found.value == value
    | _, _ => false

private structure ModuleAudit where
  env : Environment
  fromToolchain : Array Bool
  index : ModuleIdx
  isEntry : Bool

private def ModuleAudit.reject (audit : ModuleAudit) (reason : String) (name : Name) : IO Unit :=
  emit "forbidden" [("reason", .str reason), ("name", jsonName name),
    ("module", jsonName audit.env.header.moduleNames[audit.index.toNat]!)]

private def ModuleAudit.implementations (audit : ModuleAudit) : Array (Name × Name) :=
  Compiler.implementedByAttr.ext.getModuleEntries audit.env audit.index

private def ModuleAudit.extensions (audit : ModuleAudit) (data : ModuleData) : IO Unit := do
  let { env, index, .. } := audit
  let reject := audit.reject
  for (name, implementation) in audit.implementations do
    unless isInductiveCtorIdxPair env name implementation do
      reject "attribute" name
  for (name, _) in externAttr.ext.getModuleEntries env index do reject "attribute" name
  for (name, _) in exportAttr.ext.getModuleEntries env index do reject "attribute" name
  for attr in [regularInitAttr, builtinInitAttr] do
    for (name, _) in attr.ext.getModuleEntries env index ++ attr.ext.getModuleIREntries env index do
      reject "attribute" name
  for entry in Elab.macroAttribute.ext.ext.getModuleEntries env index do
    let entry := match entry with | .global entry | .scoped _ entry => entry
    reject "macro" entry.key
  -- A scoped instance changes the text after an `open`, wherever that stands.
  for entry in Meta.instanceExtension.ext.getModuleEntries env index do
    if let .scoped _ entry := entry then reject "scoped" (entry.globalName?.getD .anonymous)
  -- Lean tags the eliminators it derives from a type itself.
  for name in Elab.Term.elabAsElim.ext.getModuleEntries env index do
    let derived := isAuxRecursor env name || match env.find? name.getPrefix with
      | some (.inductInfo _) | some (.ctorInfo _) => true
      | _ => false
    unless derived || (← isSameCtorMatch env name) do reject "attribute" name
  let checked := [``Lean.Elab.Term.elabAsElim, ``Lean.Compiler.implementedByAttr, ``Lean.externAttr, ``Lean.exportAttr,
    ``Lean.regularInitAttr, ``Lean.builtinInitAttr, ``Lean.Elab.macroAttribute]
  for (extension, entries) in data.entries do
    if entries.size > 0 && !checked.contains extension && !dataExtensions.contains (toString extension) then
      reject "extension" extension

/-- What the axioms of a constant can come from. -/
private def usedConstants (info : ConstantInfo) : Array Name :=
  let used := info.type.getUsedConstants
  match info with
  | .defnInfo info => used ++ info.value.getUsedConstants
  | .thmInfo info => used ++ info.value.getUsedConstants
  | .opaqueInfo info => used ++ info.value.getUsedConstants
  | .inductInfo info => used ++ info.ctors.toArray
  | _ => used

/-- Toolchain modules whose declarations a model or proof has no use for, but code that runs in the
elaborator needs. A `local` attribute registers such code without leaving an extension entry. -/
private def elaboratorModules : List Name :=
  [`Lean.Elab, `Lean.Meta, `Lean.CoreM, `Lean.Environment, `Lean.AddDecl, `Lean.Compiler]

private def ModuleAudit.elaboratorUse? (audit : ModuleAudit) (info : ConstantInfo) : Option Name :=
  (usedConstants info).find? fun used =>
    match audit.env.getModuleIdxFor? used with
    | some index => audit.fromToolchain[index.toNat]! &&
        elaboratorModules.any (·.isPrefixOf audit.env.header.moduleNames[index.toNat]!)
    | none => false

private def ModuleAudit.constants (audit : ModuleAudit) (data : ModuleData) : IO Unit := do
  let env := audit.env
  let implementations := audit.implementations
  for name in data.constNames, info in data.constants do
    let generated := match name with
      | .str parent "_impl" => implementations.contains (parent, name) && isInductiveCtorIdxPair env parent name
      | _ => isGeneratedRecursion env name
    let reason? := match info with
      | .axiomInfo _ => some "axiom"
      -- The `partial` read loop of the oracle entry, the one place the source scan allows it.
      | .opaqueInfo _ =>
        if audit.isEntry && isGeneratedRecursion env (.str name "_unsafe_rec") then none else some "opaque"
      | info =>
        if generated then none
        else if info.isUnsafe || info.isPartial then some "unsafe"
        else if hasReservedSuffix name then some "reserved"
        else if audit.elaboratorUse? info |>.isSome then some "elaborator"
        else none
    if let some reason := reason? then
      audit.reject reason name

/-- Whether a proposition holds by its form alone: `True`, `x = x`, or a conclusion that repeats a
hypothesis. `hyps` are the hypotheses in scope, each with the binder depth it was stated at. -/
private partial def isTrivial (type : Expr) (hyps : List (Expr × Nat) := []) (depth := 0) : Bool :=
  let type := type.consumeMData.headBeta
  if hyps.any fun (hyp, at_) => hyp.liftLooseBVars 0 (depth - at_) == type then true else
  match type with
  | .forallE _ domain body _ => isTrivial body ((domain.consumeMData, depth) :: hyps) (depth + 1)
  | .letE _ _ value body _ => isTrivial (body.instantiate1 value) hyps depth
  | .const ``True _ => true
  | _ =>
    let same (lhs rhs : Expr) := lhs.consumeMData == rhs.consumeMData
    match type.getAppFnArgs with
    | (``Eq, #[_, lhs, rhs]) | (``Iff, #[lhs, rhs]) | (``HEq, #[_, lhs, _, rhs])
    | (``LE.le, #[_, _, lhs, rhs]) | (``GE.ge, #[_, _, lhs, rhs]) =>
      same lhs rhs || match lhs.consumeMData.getAppFnArgs, rhs.consumeMData with
        | (``BEq.beq, #[_, _, lhs, rhs]), .const ``Bool.true _ => same lhs rhs
        | _, _ => false
    | (``And, #[lhs, rhs]) => isTrivial lhs hyps depth && isTrivial rhs hyps depth
    | (``Or, #[lhs, rhs]) => isTrivial lhs hyps depth || isTrivial rhs hyps depth
    | (``Not, #[.const ``False _]) => true
    | _ => false

/-- The axioms each constant reachable from `roots` depends on. One walk collects the reversed
dependency graph, then each axiom marks everything that reaches it. -/
private def axiomUsers (env : Environment) (roots : Array Name) :
    IO (Std.HashMap Name Nat × Array (Name × Array Bool)) := do
  let mut ids : Std.HashMap Name Nat := {}
  let mut names := #[]
  let mut users : Array (Array Nat) := #[]
  let mut axioms := #[]
  for root in roots do
    unless ids.contains root do
      ids := ids.insert root names.size
      names := names.push root
      users := users.push #[]
  let mut next := 0
  while h : next < names.size do
    let name := names[next]
    let some info := env.find? name | throw <| IO.userError s!"constant {name} is not declared"
    if info matches .axiomInfo _ then axioms := axioms.push next
    for used in usedConstants info do
      match ids[used]? with
      | some id => users := users.modify id (·.push next)
      | none =>
        ids := ids.insert used names.size
        names := names.push used
        users := users.push #[next]
    next := next + 1
  let mut marks := #[]
  for ax in axioms do
    let mut marked := (Array.replicate names.size false).set! ax true
    let mut pending := #[ax]
    while let some id := pending.back? do
      pending := pending.pop
      for user in users[id]! do
        unless marked[user]! do
          marked := marked.set! user true
          pending := pending.push user
    marks := marks.push (names[ax]!, marked)
  return (ids, marks)

/-- The modules outside the toolchain that `data` imports itself. `checkParts` has made sure that
each part of the module names the same ones, because `leanchecker` reads those of another part. -/
private def projectImports (env : Environment) (fromToolchain : Array Bool) (data : ModuleData) :
    Json :=
  .arr <| data.imports.filterMap fun used => match env.getModuleIdx? used.module with
    | some index => if fromToolchain[index.toNat]! then none else some (jsonName used.module)
    -- An import that is not loaded is named, so that nobody takes the list for complete.
    | none => some (jsonName used.module)

/-- The modules `roots` import, themselves included. -/
private def importClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut pending := roots
  while let some module := pending.back? do
    pending := pending.pop
    if seen.contains module then continue
    seen := seen.insert module
    if let some index := env.getModuleIdx? module then
      for used in env.header.moduleData[index.toNat]!.imports do
        pending := pending.push used.module
  return seen

/-- Refuses compiled files beside a module that do not belong to it. A `module` has three `.olean`
parts, which repeat the header of the main one, and any other file has one. `leanchecker` takes the
declarations from the last part that exists and the imports from the main part, while Lean imports
the last part of a `module` and only the main part of any other file. So where the parts do not fit
together, the kernel would check something else than what this audit reads. Lake's own record of
the files does not help here: whoever adds a part can change that too. -/
private def checkParts (module : Name) (data : ModuleData) : IO Unit := do
  let main ← findOLean module
  let refuse (file : System.FilePath) (reason : String) : IO Unit := throw <| IO.userError
    s!"{file} does not belong to the compiled module {module}, {reason}. Something other than Lean wrote it, so nothing is proved. Run `lake clean` in formal/, or `bluffproof verify --fresh`, which does not use the build directory."
  let parts := #[main, main.addExtension "server", main.addExtension "private"]
  if data.isModule then
    for file in parts, (part, _) in ← readModuleDataParts parts do
      unless part.isModule && part.imports == data.imports do
        refuse file "whose parts name different imports"
  else
    for file in #[parts[1]!, parts[2]!, main.withExtension "ir.sig", main.withExtension "ir"] do
      if ← file.pathExists then refuse file "which is not a `module` and has one file only"

/-- Refuses what `leanchecker` would take from a compiled module without a check. It replays each
declaration in the kernel, but it leaves some to a comparison at the end or does not compare them:

- It looks constructors and recursors up by the name inside the entry, while Lean imports the name
  of the entry. So one under another name is never looked at.
- It adds `Quot` for each quotient entry and ignores what the entry says.
- It replays an inductive type from its name, type and constructors, together with whatever its
  list of mutual types names. It does not compare the number of indices or whether the type is
  recursive, by which the kernel decides when two values are equal. The recursor holds the number of
  indices too, and that one it compares.

Lean writes none of this, but someone who can write to the build directory can. -/
private def checkDeclarations (env : Environment) (module : Name) (index : ModuleIdx)
    (data : ModuleData) : IO Unit := do
  let refuse (name : Name) (reason : String) : IO Unit := throw <| IO.userError
    s!"the compiled module {module} holds a declaration that the kernel check would not read: {name} {reason}. Something other than Lean wrote it, so nothing is proved. Run `lake clean` in formal/, or `bluffproof verify --fresh`, which does not use the build directory."
  let own? (name : Name) : Option ConstantInfo :=
    if env.getModuleIdxFor? name == some index then env.find? name else none
  unless data.constNames.size == data.constants.size do refuse module "has names without declarations"
  for name in data.constNames, info in data.constants do
    unless info.name == name do refuse name s!"stands for {info.name}"
    if info matches .quotInfo _ then refuse name "is a quotient"
    let .inductInfo type := info | continue
    for other in type.all do
      let fits := match own? other with
        | some (.inductInfo mutualType) => mutualType.all == type.all
        | _ => false
      unless fits do refuse name s!"is defined together with {other}, which does not say so"
    let some (.recInfo recursor) := own? (mkRecName name) | refuse name "has no recursor"
    unless recursor.numParams == type.numParams && recursor.numIndices == type.numIndices do
      refuse name "has other indices than its recursor"
    for constructor in type.ctors do
      let some (.ctorInfo constructor) := own? constructor
        | refuse name s!"names {constructor}, which is no constructor"
      if !type.isRec && takesOneOf type.all constructor.type then
        refuse name "is recursive and does not say so"
where
  takesOneOf (types : List Name) : Expr → Bool
    | .forallE _ field rest _ =>
      (field.find? fun part => part.isConst && types.contains part.constName!).isSome
        || takesOneOf types rest
    | _ => false

/-- What the compiled `main` can run, by the names in its definitions. Lean compiles a recursive
definition from `f._unsafe_rec`. The walk stops at each spec's `evalWireJson`, and what it finds
outside the entry module, `Specs.OracleWire` and the toolchain fails. -/
private def auditOracle (env : Environment) (fromToolchain : Array Bool) (entry : Name) :
    IO Unit := do
  let mut seen : NameSet := {}
  let mut pending := #[`main]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some index := env.getModuleIdxFor? name | continue
    if fromToolchain[index.toNat]! then continue
    let owner := env.header.moduleNames[index.toNat]!
    if name == owner ++ `evalWireJson && (`Specs).isPrefixOf owner then continue
    unless owner == entry || owner == `Specs.OracleWire do
      emit "forbidden" [("reason", "oracle"), ("name", jsonName name), ("module", jsonName owner)]
      continue
    let some info := env.find? name | continue
    pending := pending ++ usedConstants info
    if env.contains (.str name "_unsafe_rec") then pending := pending.push (.str name "_unsafe_rec")

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "expected one input file"
  let input ← readInput path
  let proofs := input.specs.map (·.module) ++ input.checks
  let (env, fromToolchain) ← loadModules input (proofs ++ input.entry?.toArray) (loadExts := false)
  let selected := importClosure env proofs
  let mut roots := #[]
  let mut modules : Nat := 0
  for module in env.header.moduleNames, data in env.header.moduleData, isToolchain in fromToolchain do
    if isToolchain then continue
    checkParts module data
    let some index := env.getModuleIdx? module | throw <| IO.userError s!"{module} is not loaded"
    checkDeclarations env module index data
  for module in env.header.moduleNames, data in env.header.moduleData, position in [0:env.header.moduleNames.size] do
    if fromToolchain[position]! then continue
    modules := modules + 1
    emit "module" [("name", jsonName module), ("proves", selected.contains module),
      ("declarations", data.constNames.size), ("imports", projectImports env fromToolchain data)]
    let some index := env.getModuleIdx? module | throw <| IO.userError s!"{module} is not loaded"
    let audit : ModuleAudit := { env, fromToolchain, index, isEntry := input.entry? == some module }
    audit.extensions data
    audit.constants data
    roots := roots ++ data.constNames
  if let some entry := input.entry? then auditOracle env fromToolchain entry
  let (ids, marks) ← axiomUsers env roots
  let axiomsOf (name : Name) : Array Name := match ids[name]? with
    | some id => marks.filterMap fun (ax, marked) => if marked[id]! then some ax else none
    | none => #[]
  for name in roots do
    for ax in axiomsOf name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        emit "disallowed" [("name", jsonName name), ("axiom", jsonName ax)]
  let mut theorems : Nat := 0
  for { module, .. } in input.specs, position in [0:input.specs.size] do
    let some index := env.getModuleIdx? module | throw <| IO.userError s!"{module} is not loaded"
    let data := env.header.moduleData[index.toNat]!
    let instances := (Meta.instanceExtension.ext.getModuleEntries env index).foldl (init := {})
      fun (instances : NameSet) entry => match entry with
        | .global entry | .scoped _ entry => (entry.globalName?.map instances.insert).getD instances
    for name in data.constNames, info in data.constants do
      let .thmInfo info := info | continue
      theorems := theorems + 1
      emit "theorem" [("spec", position), ("name", jsonName name),
        ("user", jsonName ((privateToUserName? name).getD name)), ("private", isPrivateName name),
        ("generated", isDerivedTheorem env instances data.constNames name), ("trivial", isTrivial info.type),
        ("axioms", .arr ((axiomsOf name).map jsonName))]
  emit "complete" [("modules", modules), ("specs", input.specs.size), ("theorems", theorems)]
  return 0
