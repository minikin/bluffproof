
/-! The main audit. No code of a loaded module runs here: `loadExts := false` keeps Lean from
evaluating the declarations that attributes and `initialize` register. -/

/-- Extensions whose entries are plain data in any project module. An entry anywhere else can make
Lean run project code, compile a definition to something else or give text another meaning, so it
fails the audit. -/
private def dataExtensions : Std.HashSet String := .ofList [
  "Lean.protectedExt", "Lean.errorExplanationExt", "_private.Lean.Namespace.0.Lean.namespacesExt",
  "Lean.auxRecExt", "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
  "Lean.noConfusionExt", "Lean.declRangeExt", "Lean.docStringExt",
  "_private.Lean.DocString.Extension.0.Lean.inheritDocStringExt",
  "_private.Lean.DocString.Extension.0.Lean.moduleDocExt", "Lean.noncomputableExt",
  "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt", "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt",
  "Lean.classExtension", "reducibilityCore", "reducibilityExtra", "recExt", "Lean.Compiler.inlineAttrs",
  "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
  "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt", "Lean.projectionFnInfoExt",
  "Lean.auxParentProjInfoExt", "_private.Lean.Structure.0.Lean.structureExt", "Lean.Linter.linterSetsExt",
  "envLinterSnapshotExt", "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt", "Lean.matchPatternAttr",
  "Lean.Meta.Match.Extension.extension", "Lean.Meta.matcherLikeExt", "Lean.Meta.instanceExtension",
  "Lean.Compiler.nospecializeAttr", "Lean.Compiler.weakSpecializeAttr",
  "Lean.Compiler.specializeAttr", "Lean.IR.declMapExt", "Lean.indirectModUseExt",
  "_private.Lean.ExtraModUses.0.Lean.extraModUses", "_private.Lean.ExtraModUses.0.Lean.isExtraRevModUseExt",
  "Lean.ppUsingAnonymousConstructorAttr", "Lean.ppNoDotAttr",
  "Lean.Meta.coeExt", "Lean.Parser.Term.Doc.recommendedSpellingByNameExt", "Lean.Parser.Term.Doc.recommendedSpellingExt",
  "Lean.Meta.coeDeclAttr", "Lean.Linter.deprecatedAttr", "Lean.Elab.deprecatedSyntaxExt",
  "Lean.neverExtractAttr", "Lean.IR.UnboxResult.unboxAttr",
  "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
  "Lean.Compiler.LCNF.monoTypeExt", "Lean.Compiler.LCNF.baseExt", "Lean.Compiler.LCNF.monoExt",
  "Lean.Compiler.LCNF.impureSigExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
  "Lean.Compiler.LCNF.specExtension",
  "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
  "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
  "Lean.Compiler.LCNF.postponedCompileDeclsExt", "Lean.Parser.Tactic.Doc.tacticAlternativeExt",
  "Lean.Parser.Tactic.Doc.knownTacticTagExt", "Lean.Parser.Tactic.Doc.tacticTagExt",
  "Lean.Parser.Tactic.Doc.tacticDocExtExt", "Lean.Parser.Tactic.Doc.tacticNameExt",
  "Lean.deprecatedModuleExt", "Lean.backwardDefeqAttr", "Lean.defeqAttr", "Lean.Meta.recursorAttribute",
  "Lean.Meta.eqnOptionsExt", "Lean.Meta.congrKindsExt", "Lean.Meta.congrExtension",
  "Lean.Meta.simpExtension", "Lean.Meta.sevalSimpExtension", "Lean.Meta.completionBlackListExt",
  "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
  "Lean.Linter.lintLogExt", "Lean.Linter.codeQualityLogExt",   "Lean.identifierSuggestForAttr.existingToIncorrect", "Lean.identifierSuggestForAttr.incorrectToExisting",
  "Lean.Elab.deprecatedArgExt",   "Lean.Elab.Structural.eqnInfoExt", "Lean.Elab.WF.eqnInfoExt",
  "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
  "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsSimpExtension", "Lean.Elab.WF.wfPreprocessSimpExtension",
  "Lean.Elab.PartialFixpoint.eqnInfoExt", "Lean.Meta.Monotonicity.monotoneExt", "Lean.Meta.funIndInfoExt",
  "_private.Lean.Elab.Tactic.Grind.Annotated.0.Lean.Elab.Tactic.Grind.grindAnnotatedExt",
  "Lean.LibrarySuggestions.moduleDenyListExt", "Lean.LibrarySuggestions.nameDenyListExt",
  "Lean.LibrarySuggestions.typePrefixDenyListExt", "cbvOpaqueExt", "cbvEvalExt",
  "Lean.Meta.Sym.Simp.symSimpExtension", "symSimpVariantExtension", "symDSimpVariantExtension",
  "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.symbolPrioExt",
  "Lean.Meta.Ext.extExtension", "Lean.Meta.Grind.homoExt", "Lean.Meta.Grind.homoSourceTypesExt",
  "Lean.Meta.Grind.homoPredExt", "Lean.Meta.Grind.normExt", "Lean.Meta.Grind.grindExt",
  "Lean.Meta.Grind.liaExt", "Lean.Elab.Tactic.Omega.bitvec_to_nat", "Lean.Meta.NormCast.pushCastExt",
  "Lean.Meta.NormCast.normCastExt.up", "Lean.Meta.NormCast.normCastExt.down",
  "Lean.Meta.NormCast.normCastExt.squash", "Lean.Meta.Symm.symmExt", "Lean.Meta.Rfl.reflExt",
  "Lean.Meta.Tactic.BVDecide.bvNormalizeExt", "Lean.Meta.Tactic.BVDecide.symIntToBitVecExt",
  "Lean.Meta.Tactic.BVDecide.metaIntToBitVecExt", "Lean.bool_to_prop",
  "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.skipExt",
  "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.skipSuffixExt",
  "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.muteExt", "Std.Internal.treeTacExt",
  "Lean.Elab.Tactic.Do.SpecAttr.mvcgenSimpExt", "specMap", "internalSpecMap",
  "Lean.Elab.Tactic.Do.SpecAttr.specInvariantAttr", "Lean.Elab.Command.assertExistsExt",
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.triggerDenyListExt"
]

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
    unless derived do reject "attribute" name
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
    unless isToolchain do checkParts module data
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
