/-! Reads the project's Lean files with Lean's own parser. Shared by the source check, which runs
before the build, and the meaning check, which runs after it. -/

namespace Source

/- Indexing a syntax node needs no proof about its size. Lean would search for one at each of the
many places below, which takes longer than all the checks. -/
macro_rules | `(tactic| get_elem_tactic) => `(tactic| exact True.intro)

open Lean Elab

/-- A project file as the caller names it. -/
structure File where
  path : System.FilePath
  /-- Whether it is the root module of the oracle, the only one that may hold a `partial` loop. -/
  isEntry : Bool

def readFiles (json : Json) : Except String (Array File) := do
  (← (← json.getObjVal? "files").getArr?).mapM fun file => return {
    path := ← (← file.getObjVal? "path").getStr?
    isEntry := ← (← file.getObjVal? "entry").getBool? }

/-- A construct that is not allowed, with what to write instead. -/
structure Refusal where
  construct : String
  fix : String

/-- Attributes that only steer proofs, the size of the compiled code or printing. -/
def allowedAttributes : List Name :=
  [`inline, `always_inline, `noinline, `specialize, `nospecialize, `reducible, `irreducible, `simp,
    `ext, `grind, `lia, `refl, `symm, `congr, `norm_cast, `push_cast, `pp_nodot, `expose,
    `no_expose]

private def attributeRefusal? (attr : Syntax) : Option Refusal :=
  let name := if attr.isOfKind ``Parser.Attr.simple then attr[0].getId.eraseMacroScopes
    else match attr.getKind with
      | ``Parser.Attr.simp => `simp
      | ``Parser.Attr.ext => `ext
      | ``Parser.Attr.grind => `grind
      | ``Parser.Attr.lia => `lia
      | ``Parser.Attr.norm_cast => `norm_cast
      | ``Parser.Attr.specialize => `specialize
      | kind => kind.componentsRev.headD kind
  if allowedAttributes.contains name then none else some {
    construct := s!"the attribute `{name}`"
    fix := s!"Remove it. Allowed: {", ".intercalate (allowedAttributes.map toString)}." }

private def runsCode (construct : String) : Refusal :=
  { construct, fix := "It runs code while Lean checks the file. Remove it." }

private def scopedFix : String :=
  "It changes what later text means without showing there. Remove it, and declare what you need for the whole file."

/-- What is refused wherever it stands, also inside a term or a proof. -/
private def nodeRefusal? (node : Syntax) : Option Refusal :=
  match node.getKind with
  | ``Parser.Term.scoped => some { construct := "`scoped`", fix := scopedFix }
  | ``Parser.Term.local => some { construct := "`local`", fix := scopedFix }
  | ``Parser.Term.attrInstance => attributeRefusal? node[1]
  | ``Parser.Command.openRenaming => some {
      construct := "`open ... renaming`", fix := "Open the namespace and use the declared names." }
  | ``Parser.Command.computedFields => some {
      construct := "`computed_fields`", fix := "Compute the value with a function." }
  | ``Parser.Command.meta => some (runsCode "`meta`")
  | ``Parser.Command.unsafe | ``Parser.Term.unsafe => some {
      construct := "`unsafe`", fix := "The kernel does not check it. Write a safe definition." }
  | ``Lean.includeStr => some {
      construct := "`include_str`"
      fix := "Lake does not rebuild when the file it reads changes. Write the text in the Lean file." }
  | ``Lean.byElab => some (runsCode "`by_elab`")
  | ``Parser.Term.idbg | ``Parser.Term.doIdbg => some (runsCode "`idbg`")
  | ``Parser.Term.elabToSyntax => some (runsCode "`elabToSyntax`")
  | ``Parser.Tactic.runTac => some (runsCode "`run_tac`")
  | ``Parser.Term.leading_parser | ``Parser.Term.trailing_parser => some (runsCode "a parser")
  | ``Parser.Term.set_option | ``Parser.Tactic.set_option => some {
      construct := "`set_option`", fix := "Set it under `leanOptions` in lakefile.toml, if it is allowed there." }
  | ``Parser.Tactic.nativeDecide => some {
      construct := "`native_decide`", fix := "It trusts the compiler. Use `decide`, `simp` or `omega`." }
  | ``Parser.Tactic.bvDecide | ``Parser.Tactic.bvCheck | ``Parser.Tactic.bvTrace => some {
      construct := "`bv_decide`", fix := "It trusts the compiler. Use `decide`, `simp` or `omega`." }
  | ``Parser.Term.sorry | ``Parser.Tactic.tacticSorry | ``Parser.Tactic.tacticAdmit => some {
      construct := "`sorry`", fix := "Finish the proof." }
  | _ => none

/-- Every refused construct in `stx`, with the node that holds it. -/
partial def refusals (stx : Syntax) (found : Array (Syntax × Refusal) := #[]) :
    Array (Syntax × Refusal) :=
  match stx with
  | .node _ _ args =>
    let found := match nodeRefusal? stx with
      | some refusal => found.push (stx, refusal)
      | none => found
    args.foldl (fun found arg => refusals arg found) found
  | _ => found

/-- The first word of a command, as in `variable`. -/
private def leadingWord (command : Syntax) : String :=
  let rec first : Syntax → Option String
    | .atom _ text => some text.trimAscii.toString
    | .ident _ raw _ _ => some raw.toString
    -- `local` and `scoped` are refused by name.
    | .node _ ``Parser.Term.attrKind _ => none
    | .node _ _ args => args.attach.findSome? fun ⟨arg, _⟩ => first arg
    | .missing => none
  (first command).getD (toString command.getKind)

private def commandRefusal (command : Syntax) : Refusal :=
  let word := leadingWord command
  let fix := match command.getKind with
    | ``Parser.Command.variable => "Write the binders in each declaration, where a reader sees them."
    | ``Parser.Command.include | ``Parser.Command.omit =>
      "It adds hypotheses to a theorem without showing them in its text. State them in the theorem."
    | ``Parser.Command.notation | ``Parser.Command.mixfix | ``Parser.Command.syntaxAbbrev
    | ``Parser.Command.syntax | ``Parser.Command.macro | ``Parser.Command.macro_rules
    | ``Parser.Command.binderPredicate =>
      "It changes what later text means. Define a function and call it by name."
    | ``Lean.guardMsgsCmd => "It hides the errors of the next command. Remove it."
    | ``Parser.Command.export => "It gives a declaration a second name. Use the declared name."
    | ``Parser.Command.deriving => "Use a `deriving` clause on the type."
    | ``Parser.Command.classAbbrev => "Write `class ... extends ...`."
    | ``Parser.Command.exit => "Lean ignores the text after it. Remove it."
    | ``Parser.Command.set_option => "Set it under `leanOptions` in lakefile.toml, if it is allowed there."
    | _ => "Remove it. A project file holds imports, `namespace`, `section`, `open`, `def`, `abbrev`, `structure`, `class`, `inductive`, `instance`, `theorem`, `example`, `mutual` and `#print axioms`."
  let word := if command.isOfKind ``Parser.Command.classAbbrev then "class abbrev" else word
  { construct := s!"the command `{word}`", fix }

/-- Whether `command` declares the read loop of the oracle, which Lean cannot prove to end. -/
private def isReadLoop (file : File) (declaration : Syntax) : Bool :=
  file.isEntry && declaration[1].isOfKind ``Parser.Command.definition &&
    declaration[1][1][0].getId == `loop

/-- What is refused in a command because of its kind. Any command not named here is refused. -/
partial def commandRefusals (file : File) (command : Syntax) : Array (Syntax × Refusal) :=
  match command.getKind with
  | ``Parser.Command.namespace | ``Parser.Command.section | ``Parser.Command.end
  | ``Parser.Command.open | ``Parser.Command.universe | ``Parser.Command.moduleDoc
  | ``Parser.Command.printAxioms | ``Parser.Command.print | ``Parser.Command.check => #[]
  | ``Parser.Command.in =>
    commandRefusals file command[0] ++ commandRefusals file command[2]
  | ``Parser.Command.mutual => command[1].getArgs.flatMap (commandRefusals file)
  | ``Parser.Command.attribute =>
    command[2].getSepArgs.filterMap fun attr =>
      if attr.isOfKind ``Parser.Term.attrInstance then none else some (attr, {
        construct := "`attribute [-...]`"
        fix := "It changes how later text is read. Name the lemma to leave out in the proof, as in `simp [-lemma]`." })
  | ``Parser.Command.declaration =>
    let modifiers := command[0]
    let isPartial := (modifiers.find? (·.isOfKind ``Parser.Command.partial)).isSome
    let notPartial := if isPartial && !isReadLoop file command then #[(command, {
        construct := "`partial`"
        fix := "The kernel cannot check it. Give the recursion a `termination_by`." })] else #[]
    notPartial ++ match command[1].getKind with
    | ``Parser.Command.abbrev | ``Parser.Command.definition | ``Parser.Command.theorem
    | ``Parser.Command.instance | ``Parser.Command.example | ``Parser.Command.inductive
    | ``Parser.Command.classInductive | ``Parser.Command.structure => #[]
    | _ => #[(command[1], commandRefusal command[1])]
  | _ => #[(command, commandRefusal command)]

/-- The `example` commands in `command`. -/
partial def examples (command : Syntax) : Nat :=
  match command.getKind with
  | ``Parser.Command.declaration => if command[1].isOfKind ``Parser.Command.example then 1 else 0
  | ``Parser.Command.in => examples command[2]
  | ``Parser.Command.mutual => command[1].getArgs.foldl (fun n command => n + examples command) 0
  | _ => 0

structure Header where
  imports : Array Import
  «syntax» : Syntax
  input : Parser.InputContext
  isPrelude : Bool
  state : Parser.ModuleParserState
  messages : MessageLog

def readHeader (file : File) : IO Header := do
  let source ← IO.FS.readFile file.path
  let input := Parser.mkInputContext source file.path.toString
  let (header, state, messages) ← Parser.parseHeader input
  return { imports := HeaderSyntax.imports header, «syntax» := header.raw, input, state, messages
           isPrelude := !header.raw[1].isNone }

def errorText? (messages : MessageLog) : IO (Option (Nat × String)) := do
  let some error := messages.toList.find? (·.severity matches .error) | return none
  return some (error.pos.line, (← error.data.toString).trimAscii.toString)

/-- Runs a scope command of Lean itself, so that `namespace`, `section`, `end` and `open` take
effect. Errors are left to the build. Each namespace is opened on its own, because the project's
are unknown before the build, and an unknown one would keep the others closed. -/
partial def enterScope (input : Parser.InputContext) (state : Command.State) (command : Syntax) :
    IO Command.State := do
  let run (command : Syntax) (state : Command.State) : IO Command.State := do
    let context := { fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none }
    match ← ((Command.elabCommand command).run context |>.run state).toBaseIO with
    | .ok ((), after) => return { after with messages := {}, infoState := {} }
    | .error _ => return state
  match command.getKind with
  | ``Parser.Command.namespace | ``Parser.Command.section | ``Parser.Command.end
  | ``Parser.Command.universe => run command state
  | ``Parser.Command.open =>
    let body := command[1]
    let position := match body.getKind with
      | ``Parser.Command.openSimple => some 0
      | ``Parser.Command.openScoped => some 1
      | _ => none
    let some position := position | run command state
    body[position].getArgs.foldlM (init := state) fun state name =>
      run (command.setArg 1 (body.setArg position (mkNullNode #[name]))) state
  | _ => return state

/-- Calls `visit` with every declaration in `command` and the scope it stands in. -/
partial def forDeclarations (state : Command.State) (header : Header) (command : Syntax)
    (visit : Command.State → Syntax → IO Unit) : IO Unit := do
  match command.getKind with
  | ``Parser.Command.declaration => visit state command
  | ``Parser.Command.mutual =>
    for command in command[1].getArgs do forDeclarations state header command visit
  | ``Parser.Command.in =>
    forDeclarations (← enterScope header.input state command[0]) header command[2] visit
  | _ => pure ()

/-- The full name of a declaration that is written as `name` in `scope`. -/
def fullName (scope : Command.Scope) (name : Name) : Name :=
  if (`_root_).isPrefixOf name then name.replacePrefix `_root_ .anonymous
  else scope.currNamespace ++ name

def isPrivate (command : Syntax) : Bool :=
  (command[0].find? (·.isOfKind ``Parser.Command.private)).isSome

/-- Parses the commands of a file and calls `visit` with each one and the scope it stands in.
Returns the place and text of the first parse error. -/
partial def forCommands (header : Header) (env : Environment) (options : Options)
    (visit : Command.State → Syntax → IO Unit) : IO (Option (Nat × String)) := do
  let rec go (state : Command.State) (parser : Parser.ModuleParserState) : IO (Option (Nat × String)) := do
    let scope := state.scopes.head!
    let context := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace,
                     openDecls := scope.openDecls }
    let (command, parser, messages) := Parser.parseCommand header.input context parser {}
    if let some error ← errorText? messages then return some error
    if command.isOfKind ``Parser.Command.eoi then return none
    visit state command
    if Parser.isTerminalCommand command then return none
    let next ← if command.isOfKind ``Parser.Command.in then pure state
      else enterScope header.input state command
    go next parser
  if let some error ← errorText? header.messages then return some error
  go (Command.mkState env {} options) header.state

end Source
