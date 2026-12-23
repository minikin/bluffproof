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

/-- Loads `modules` with the toolchain directory first, so no project file can stand in for a
toolchain module. Returns, by module index, whether the toolchain directory supplied it. -/
def loadModules (input : AuditInput) (modules : Array Name) (loadExts : Bool) :
    IO (Environment × Array Bool) := do
  searchPathRef.set (input.toolchainLib :: input.projectLibs)
  let env ← importModules (modules.map fun module => { module }) {} (loadExts := loadExts)
  let fromToolchain ← env.header.moduleNames.mapM fun module =>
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
