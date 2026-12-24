import Lean

/-! Shared by the two audit programs. Both import only the toolchain, load the project's modules
as data and print one JSON record per line. -/

open Lean

/-- The first and last line of a block. -/
abbrev LineRange := Nat × Nat

def LineRange.contains (range : LineRange) (line : Nat) : Bool :=
  range.1 ≤ line && line ≤ range.2

/-- Where the generated blocks of a compiled feature are. -/
structure Blocks where
  types : LineRange
  wire : LineRange
  examples : LineRange
  /-- The theorem of each rule, in the order of the feature. -/
  rules : Array Name
  /-- Whether the model is a machine that runs commands. -/
  machine : Bool

structure AuditSpec where
  module : Name
  /-- Set for a compiled feature. -/
  blocks? : Option Blocks

structure AuditInput where
  toolchainLib : System.FilePath
  /-- The project directories Lake writes `.olean` files to. -/
  projectLibs : List System.FilePath
  specs : Array AuditSpec
  /-- The specs' Check modules. -/
  checks : Array Name
  /-- The oracle entry, when the project has one. -/
  entry? : Option Name

private def readName (json : Json) : Except String Name := do
  let name := (← json.getStr?).toName
  if name.isAnonymous then throw s!"invalid module name {json.compress}"
  return name

private def readRange (json : Json) (field : String) : Except String LineRange := do
  let range ← json.getObjVal? field
  return (← (← range.getArrVal? 0).getNat?, ← (← range.getArrVal? 1).getNat?)

private def readSpec (json : Json) : Except String AuditSpec := do
  let blocks? ← match ← json.getObjVal? "blocks" with
    | .null => pure none
    | blocks => pure (some {
        types := ← readRange blocks "types"
        wire := ← readRange blocks "wire"
        examples := ← readRange blocks "examples"
        rules := ← (← (← blocks.getObjVal? "rules").getArr?).mapM readName
        machine := ← (← blocks.getObjVal? "machine").getBool? })
  return { module := ← readName (← json.getObjVal? "module"), blocks? }

def readInput (path : System.FilePath) : IO AuditInput := do
  let text ← IO.FS.readFile path
  IO.ofExcept do
    let json ← Json.parse text
    let paths ← (← json.getObjVal? "projectLibs").getArr?
    let entry? ← match ← json.getObjVal? "entry" with
      | .null => pure none
      | name => pure (some (← readName name))
    return {
      toolchainLib := ⟨← (← json.getObjVal? "toolchainLib").getStr?⟩
      projectLibs := (← paths.mapM fun path => return ⟨← path.getStr?⟩).toList
      specs := ← (← (← json.getObjVal? "specs").getArr?).mapM readSpec
      checks := ← (← (← json.getObjVal? "checks").getArr?).mapM readName
      entry?
    }

private def isPathOfNames : Name → Bool
  | .anonymous => true
  | .num .. => false
  | .str parent part =>
    isPathOfNames parent && !part.isEmpty && part != "." && part != ".." &&
      part.all fun (char : Char) => 32 ≤ char.val && !"/\\:«»".contains char

/-- Whether an import can only name a file below a directory for modules. Lean joins the parts of the
name to a path, so with `«/data/Evil»` or `Init.«../Evil»` it reads any compiled file of the machine,
and `Init` makes that look like a module of Lean. The tools exchange names as text, and Lean prints
some without the quotes they need, such as ``Low.«A.B»._inaccessible``. Then `leanchecker` would check
another module, so a name must read back as itself. -/
def isModuleName (module : Name) : Bool :=
  !module.isAnonymous && isPathOfNames module && (toString module).toName == module

/-- Fails for a module that no import may name. The source check refuses such an import before the
build, so this one comes from a compiled file that something other than Lean wrote. -/
def requireModuleName (module : Name) : IO Unit := do
  unless isModuleName module do
    throw <| IO.userError s!"a compiled module imports {module}, a name that can stand for another file, so nothing is proved. Run `lake clean` in formal/, or `bluffproof verify --fresh`, which does not use the build directory."

/-- Loads `modules` with the toolchain directory first, so no project file can stand in for a
toolchain module. Returns, by module index, whether the toolchain directory supplied it. -/
def loadModules (input : AuditInput) (modules : Array Name) (loadExts : Bool) :
    IO (Environment × Array Bool) := do
  searchPathRef.set (input.toolchainLib :: input.projectLibs)
  let env ← importModules (modules.map fun module => { module }) {} (loadExts := loadExts)
  let fromToolchain ← env.header.moduleNames.mapM fun module => do
    requireModuleName module
    return (← SearchPath.findModuleWithExt [input.toolchainLib] "olean" module).isSome
  return (env, fromToolchain)

/-- The functions of a machine that a person writes: the first state, one function for each
command, and what the state shows. `Command` and `Step` are generated types. -/
def machineFunctions (env : Environment) (model : Name) : Array Name :=
  let commands := match env.find? (model ++ `Command) with
    | some (.inductInfo info) => info.ctors.toArray
    | _ => #[]
  let handlers := commands.map fun command => model ++ .mkSimple s!"on{command.getString!.capitalize}"
  let shown := if env.contains (model ++ `Step ++ `state) then #[model ++ `observe] else #[]
  #[model ++ `init] ++ handlers ++ shown

def emit (kind : String) (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj (("kind", .str kind) :: fields)).compress

def jsonName (name : Name) : Json := .str (toString name)

/-- Whether Lean made a theorem while it read another declaration, so that no `theorem` command
states it: it has no place in the source, it is an instance, or its place is inside that of another
declaration, as for the projections of a structure and a helper after `where`. The name plays no
part. Such a theorem is exempt from the source listing, not from the axiom check, and it cannot
count for a rule. The caller also compares the listing with the `theorem` commands Lean parses. -/
def isDerivedTheorem (env : Environment) (instances : NameSet) (siblings : Array Name) (name : Name) :
    Bool :=
  let range? (name : Name) := (declRangeExt.find? (level := .server) env name).map (·.range)
  match range? name with
  | none => true
  | some own => instances.contains name || siblings.any fun other =>
    other != name && (range? other).any fun range =>
      range != own && !own.pos.lt range.pos && !range.endPos.lt own.endPos

/-- Extensions whose entries are plain data in any project module. An entry anywhere else can make
Lean run project code, compile a definition to something else or give text another meaning, so it
fails the audit. -/
def dataExtensions : Std.HashSet String := .ofList [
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
