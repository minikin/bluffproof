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
        examples := ← readRange blocks "examples" })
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

/-- Loads `modules` with the toolchain directory first, so no project file can stand in for a
toolchain module. Returns, by module index, whether the toolchain directory supplied it. -/
def loadModules (input : AuditInput) (modules : Array Name) (loadExts : Bool) :
    IO (Environment × Array Bool) := do
  searchPathRef.set (input.toolchainLib :: input.projectLibs)
  let env ← importModules (modules.map fun module => { module }) {} (loadExts := loadExts)
  let fromToolchain ← env.header.moduleNames.mapM fun module =>
    return (← SearchPath.findModuleWithExt [input.toolchainLib] "olean" module).isSome
  return (env, fromToolchain)

def emit (kind : String) (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj (("kind", .str kind) :: fields)).compress

def jsonName (name : Name) : Json := .str (toString name)

/-- Theorems Lean generates for a declaration, which no source line states. They are exempt from the
source listing, not from the axiom check. -/
def isGeneratedTheorem (env : Environment) (name : Name) : Bool :=
  let isInductive (name : Name) := match env.find? name with
    | some (.inductInfo _) | some (.ctorInfo _) => true
    | _ => false
  let isDefinition := match env.find? name.getPrefix with
    | some (.defnInfo _) => true
    | _ => false
  let user := (privateToUserName? name).getD name
  let isMatcher := user.getPrefix.componentsRev.any fun
    | .str _ part => part.startsWith "match_" && (part.drop 6).all Char.isDigit
    | _ => false
  user.isInternalDetail || isInductive name.getPrefix || isMatcher || match user with
    | .str _ "eq" => isInductive name.getPrefix.getPrefix
    | .str _ leaf => leaf.startsWith "eq_" || leaf.startsWith "_" ||
      (isDefinition && ["induct", "induct_unfolding", "mutual_induct", "mutual_induct_unfolding",
        "fun_cases", "fun_cases_unfolding", "congr_simp"].contains leaf) ||
      -- `grind` adds these for functions of other modules too, so the namespace is any constant.
      -- Lean reserves the name: a source file cannot declare it.
      (env.contains name.getPrefix && leaf.startsWith "hcongr_" && (leaf.drop 7).isNat)
    | _ => true
