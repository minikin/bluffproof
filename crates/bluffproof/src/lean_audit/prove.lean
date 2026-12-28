/-! The program behind `bluffproof prove`. It reads each spec the way `lean` does, one command after
the other, and helps with every theorem that has no proof yet: it looks for an input on which the
statement is false, and tries a short list of tactics.

It imports only the toolchain, and gets the text of each spec from its caller, who has refused every
command that could run code. It writes one JSON record per line to the file its caller names. It
decides nothing: `bluffproof verify` never reads these records. -/

namespace Prove

open Lean Elab Meta Statement

/-- How long one tactic may take, all tactics for one theorem, the search for one input, and one
evaluation of the model. In milliseconds. -/
def tacticLimit : Nat := 10000
def theoremLimit : Nat := 30000
def searchLimit : Nat := 3000
def evaluationLimit : Nat := 5000

/-- More memory than this ends the tactic that runs, or else the program, before the computer runs
out of it. In bytes, without the modules that Lean maps from files. -/
def memoryLimit : Nat := 3 * 1024 * 1024 * 1024

/-- The most samples for a theorem about more than one value. -/
def maxPairs : Nat := 4000

/-- The most evaluations that make an input smaller. -/
def maxShrinks : Nat := 2000

/-- Which inputs the search may use. A model that recurses on a number cannot take the large ones. -/
inductive Search where
  | none | small | all
  deriving BEq

structure Spec where
  module : Name
  file : String
  source : String
  scenarios : Array Json
  inputs : Array Json
  nats : Array Nat
  strings : Array String
  /-- The smallest and the largest number of each field with a `@range`. -/
  ranges : Array (String × Int × Int)
  /-- Theorems whose statement `compile` wrote and nobody changed. -/
  unstated : Array Name
  /-- Whether the model is still the one `compile` wrote, which knows only the scenarios. -/
  unmodeled : Bool
  /-- Whether `compile` made the spec, so that each of its theorems has to say something about
  `evaluate`. -/
  compiled : Bool
  /-- Whether the model is a machine that runs commands. -/
  machine : Bool
  /-- The theorem of each rule, in the order of the feature. -/
  rules : Array Name
  search : Search
  /-- Theorems for which an earlier run of this program ended while it tried tactics. -/
  skip : Array Name
  /-- Theorems whose search did not come back in an earlier run, and what they may use now. -/
  limited : Array (Name × Search)
  /-- Theorems that an earlier run finished, and the proof it found. -/
  known : Array (Name × Option String)
  /-- Theorems for which an earlier run ended while it looked at what they say. -/
  unjudged : Array Name

structure Input where
  toolchainLib : System.FilePath
  projectLibs : List System.FilePath
  /-- The modules that one library holds, so that Lake built them for this run. -/
  libraryModules : NameSet
  options : Options
  specs : Array Spec

private def names (json : Json) (field : String) : Except String (Array Name) := do
  (← (← json.getObjVal? field).getArr?).mapM fun name => return (← name.getStr?).toName

private def readSearch (json : Json) : Except String Search := do
  return match ← json.getStr? with
    | "all" => .all
    | "small" => .small
    | _ => .none

private def pairs (json : Json) (field : String) (read : Json → Except String α) :
    Except String (Array (Name × α)) := do
  (← (← json.getObjVal? field).getArr?).mapM fun pair => do
    return ((← (← pair.getArrVal? 0).getStr?).toName, ← read (← pair.getArrVal? 1))

private def readSpec (json : Json) : Except String Spec := do
  let array (field : String) : Except String (Array Json) := do (← json.getObjVal? field).getArr?
  return {
    module := (← (← json.getObjVal? "module").getStr?).toName
    file := ← (← json.getObjVal? "file").getStr?
    source := ← (← json.getObjVal? "source").getStr?
    scenarios := ← array "scenarios"
    inputs := ← array "inputs"
    nats := ← (← array "nats").mapM (·.getNat?)
    strings := ← (← array "strings").mapM (·.getStr?)
    ranges := ← (← array "ranges").mapM fun range => do
      return (← (← range.getArrVal? 0).getStr?, ← (← range.getArrVal? 1).getInt?, ← (← range.getArrVal? 2).getInt?)
    unstated := ← names json "unstated"
    unmodeled := ← (← json.getObjVal? "unmodeled").getBool?
    search := ← readSearch (← json.getObjVal? "search")
    skip := ← names json "skip"
    limited := ← pairs json "limited" readSearch
    known := ← pairs json "known" fun proof => return proof.getStr?.toOption
    compiled := ← (← json.getObjVal? "compiled").getBool?
    machine := ← (← json.getObjVal? "machine").getBool?
    rules := ← names json "rules"
    unjudged := ← names json "unjudged" }

def readInput (path : System.FilePath) : IO Input := do
  let text ← IO.FS.readFile path
  IO.ofExcept do
    let json ← Json.parse text
    let options ← (← (← json.getObjVal? "options").getObj?).toList.foldlM (init := {})
      fun (options : Options) (name, value) => match value with
        | .bool value => return options.setBool name.toName value
        | value => return options.set name.toName (← value.getNat?)
    return {
      toolchainLib := ⟨← (← json.getObjVal? "toolchainLib").getStr?⟩
      projectLibs := (← (← (← json.getObjVal? "projectLibs").getArr?).mapM
        fun path => return ⟨← path.getStr?⟩).toList
      libraryModules := ← (← (← json.getObjVal? "libraryModules").getArr?).foldlM (init := {})
        fun (modules : NameSet) parts => return modules.insert <|
          (← (← parts.getArr?).mapM (·.getStr?)).foldl .str .anonymous
      options
      specs := ← (← (← json.getObjVal? "specs").getArr?).mapM readSpec }

/-! ## Records and limits -/

/-- What the program is doing now, for the thread that ends it when a limit is passed. -/
structure Watch where
  output : IO.FS.Handle
  /-- When the evaluation that now runs began. -/
  evaluating : IO.Ref (Option Nat)
  /-- Stops the tactic that now runs. -/
  cancel : IO.Ref (Option IO.CancelToken)

def Watch.emit (watch : Watch) (kind : String) (fields : List (String × Json)) : IO Unit := do
  watch.output.putStrLn (Json.mkObj (("kind", .str kind) :: fields)).compress
  watch.output.flush

/-- The memory that belongs to this program alone. Only Linux says it in a file. -/
def memoryInUse : IO Nat := do
  try
    let numbers := (← IO.FS.readFile "/proc/self/statm").splitOn " " |>.filterMap (·.toNat?)
    return ((numbers[1]?.getD 0) - (numbers[2]?.getD 0)) * 4096
  catch _ => return 0

/-- Ends the program when the model does not finish or the memory runs out. The records so far stay,
and the last one names what was running. A tactic gets the chance to stop by itself first. -/
partial def Watch.guard (watch : Watch) (warned : Nat := 0) : IO Unit := do
  IO.sleep 100
  let late ← match ← watch.evaluating.get with
    | some start => pure (decide ((← IO.monoMsNow) - start > evaluationLimit))
    | none => pure false
  let full := (← memoryInUse) > memoryLimit
  if full then
    if let some cancel ← watch.cancel.get then cancel.set
  if late || (full && (warned ≥ 20 || (← watch.cancel.get).isNone)) then
    watch.emit "stopped" [("reason", .str (if late then "time" else "memory"))]
    IO.Process.exit 3
  watch.guard (if full then warned + 1 else 0)

/-- Evaluates project code. The model may recurse without an end that comes in time. -/
def Watch.evaluate (watch : Watch) (code : Unit → α) : IO α := do
  watch.evaluating.set (some (← IO.monoMsNow))
  let result ← IO.lazyPure code
  watch.evaluating.set none
  return result

/-! ## Reading a file -/

/-- One command, elaborated. -/
structure Step where
  command : Syntax
  before : Command.State
  after : Command.State
  parser : Parser.ModuleParserState
  /-- The line and text of each error, and of each warning. -/
  errors : Array (Nat × String)
  warnings : Array (Nat × String)
  usesSorry : Bool

private def isSorryWarning (message : Message) : Bool :=
  message.data.hasTag (· == `hasSorry)

/-- Reads the command at `parser` as `lean` does. `limit` is in milliseconds. -/
def step (input : Parser.InputContext) (before : Command.State) (parser : Parser.ModuleParserState)
    (limit : Option (Watch × Nat) := none) : IO Step := do
  let scope := before.scopes.head!
  let context := { env := before.env, options := scope.opts, currNamespace := scope.currNamespace,
                   openDecls := scope.openDecls }
  let (command, parser, parsed) := Parser.parseCommand input context parser {}
  let cancel ← IO.CancelToken.new
  let done ← IO.mkRef false
  if let some (watch, limit) := limit then
    watch.cancel.set (some cancel)
    let stop := (← IO.monoMsNow) + limit
    discard <| IO.asTask (prio := .dedicated) do
      while !(← done.get) do
        if (← IO.monoMsNow) > stop then
          cancel.set
          break
        IO.sleep 20
  let context : Command.Context :=
    { fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := some cancel }
  let state := { before with messages := {}, traceState := {}, infoState := { enabled := true } }
  let result ← ((Command.elabCommandTopLevel command).run context |>.run state).toBaseIO
  done.set true
  if let some (watch, _) := limit then watch.cancel.set none
  let (after, thrown) ← match result with
    | .ok ((), after) => pure (after, #[])
    | .error error => pure (before, #[((input.fileMap.toPosition (command.getPos?.getD 0)).line,
        ← (error.toMessageData.toString : BaseIO String))])
  let mut errors := thrown
  let mut warnings := #[]
  let mut usesSorry := false
  for message in parsed.toList ++ after.messages.toList do
    let text := (← message.data.toString).trimAscii.toString
    match message.severity with
    | .error => errors := errors.push (message.pos.line, text)
    | .warning =>
      if isSorryWarning message then usesSorry := true
      else warnings := warnings.push (message.pos.line, text)
    | .information => pure ()
  if ← cancel.isSet then errors := errors.push (0, "out of time")
  let after := { after with messages := {}, traceState := {}, infoState := {} }
  return { command, before, after, parser, errors, warnings, usesSorry }

/-- The `theorem` declaration in `command`, also behind `open ... in`. -/
partial def theorem? (command : Syntax) : Option Syntax :=
  if command.isOfKind ``Parser.Command.in then theorem? command[2]
  else if command.isOfKind ``Parser.Command.declaration &&
    command[1].isOfKind ``Parser.Command.theorem then some command
  else none

partial def isExample (command : Syntax) : Bool :=
  if command.isOfKind ``Parser.Command.in then isExample command[2]
  else command.isOfKind ``Parser.Command.declaration &&
    command[1].isOfKind ``Parser.Command.example

/-- The place of a proof that is nothing but `sorry`, and whether the word `by` stands before it. -/
def lonelySorry? (declaration : Syntax) : Option (Syntax × Bool) := do
  let value := declaration[1][3]
  guard <| value.isOfKind ``Parser.Command.declValSimple && value[2][0].isNone && value[3].isNone
  let body := value[1]
  if body.isOfKind ``Parser.Term.sorry then return (body, false)
  guard <| body.isOfKind ``Parser.Term.byTactic
  let tactics := body[1][0][0].getArgs
  guard <| tactics.size == 1 && tactics[0]!.isOfKind ``Parser.Tactic.tacticSorry
  return (tactics[0]!, true)

/-- The full name of the theorem that `declaration` states in `scope`, as a reader writes it. -/
def fullName (scope : Command.Scope) (declaration : Syntax) : Name :=
  let name := declaration[1][1][0].getId.eraseMacroScopes
  if (`_root_).isPrefixOf name then name.replacePrefix `_root_ .anonymous
  else scope.currNamespace ++ name

/-- The name Lean gave it. -/
def declared? (env : Environment) (name : Name) : Option Name :=
  [name, mkPrivateName env name].find? env.contains

/-! ## Searching for an input on which a statement is false -/

/-- Every value inside `json`, itself included. -/
partial def parts (json : Json) : Array Json :=
  match json with
  | .arr items => items.foldl (fun found item => found ++ parts item) #[json]
  | .obj fields => fields.toList.foldl (fun found (_, value) => found ++ parts value) #[json]
  | _ => #[json]

/-- Whether a value is one that a model which recurses on it can still take. -/
partial def isSmall : Json → Bool
  | .num number => number.mantissa.natAbs ≤ 1000
  | .str text => text.length ≤ 100
  | .arr items => items.size ≤ 100 && items.all isSmall
  | .obj fields => fields.toList.all fun (_, value) => isSmall value
  | _ => true

/-- Whether each number lies in the `@range` of its field. No caller passes another one, so a rule that
is false only there gets no input. -/
partial def Spec.allows (spec : Spec) (json : Json) (field := "") : Bool :=
  match json with
  | .num number => (spec.ranges.find? (·.1 == field)).all fun (_, least, most) =>
    number.exponent == 0 && least ≤ number.mantissa && number.mantissa ≤ most
  | .arr items => items.all (spec.allows · field)
  | .obj fields => fields.toList.all fun (name, value) => spec.allows value name
  | _ => true

/-- The module of a model that runs commands. -/
def Spec.machine? (spec : Spec) : Option Name := if spec.machine then some spec.module else none

/-- Values without the ones that came before. -/
def distinct (values : Array Json) : Array Json :=
  (values.foldl (init := (({} : Std.HashSet String), #[])) fun (seen, found) json =>
    let text := json.compress
    if seen.contains text then (seen, found) else (seen.insert text, found.push json)).2

/-- Lists of commands: how each input starts, and what is left of it after its first command. -/
def commandLists (inputs : Array Json) : Array Json :=
  let lists := (inputs.extract 0 300).filterMap fun input =>
    (input.getObjVal? "commands").toOption.bind fun list => list.getArr?.toOption
  let all := distinct <| #[.arr #[]] ++ lists.flatMap fun list =>
    let starts := (List.range (min list.size 5)).toArray.map fun size => list.extract 0 (size + 1)
    (starts ++ #[list, list.extract 1 list.size]).map .arr
  let len (json : Json) : Nat := match json with | .arr items => items.size | _ => 0
  (all.zipIdx.qsort fun (a, i) (b, j) =>
    if len a != len b then len a < len b else i < j).map (·.1)

/-- Saturated product of pool sizes, capped at `maxPairs`. -/
def totalCombinations (pools : Array (Array Json)) : Nat :=
  if pools.isEmpty then 0
  else pools.foldl (init := 1) fun acc pool => min maxPairs (acc * pool.size)

/-- The values to try for a variable of type `type`. -/
def pool (spec : Spec) (type : Expr) : Array Json :=
  let all := spec.scenarios ++ spec.inputs
  let nats := spec.nats.map fun nat => (.num (.fromNat nat) : Json)
  let found : Array Json := match type.consumeMData with
    | .const name _ =>
      if name == spec.module ++ `SpecInput then all
      else if name == ``Nat then nats
      else if name == ``Int then
        nats ++ spec.nats.filterMap fun nat => if nat == 0 then none else some (.num (.fromInt (-nat)))
      else if name == ``Bool then #[.bool false, .bool true]
      else if name == ``String then spec.strings.map .str
      else if spec.machine && name == spec.module ++ `State then commandLists all
      else inner all
    | type =>
      if spec.machine && type.isAppOf ``List && type.appArg!.isConstOf (spec.module ++ `Command) then
        commandLists all
      else inner all
  let found := found.filter (spec.allows ·)
  if spec.search == .small then found.filter isSmall else found
where
  inner (all : Array Json) : Array Json :=
    distinct ((all.extract 0 300).flatMap parts)

/-- The values of the variables for sample `index`. With several variables the first samples take
the first values of each, which are the scenarios, and the later ones are spread over all. -/
def sample (pools : Array (Array Json)) (index : Nat) : Array Json := Id.run do
  if pools.size == 1 then return #[pools[0]![index % pools[0]!.size]!]
  let total := totalCombinations pools
  if total ≤ 900 then
    let mut rest := index
    let mut values := #[]
    for pool in pools do
      let width := pool.size
      values := values.push pool[rest % width]!
      rest := rest / width
    return values
  -- The most values of each variable with at most 900 combinations.
  let near := ((List.range 31).reverse.find? (· ^ pools.size ≤ 900)).getD 1
  let first := pools.foldl (init := 1) fun acc pool => acc * min near pool.size
  let mut rest := if index < first then index else (index * 2654435761 + 12345) % 4294967296
  let mut values := #[]
  for pool in pools do
    let width := if index < first then min near pool.size else pool.size
    values := values.push pool[rest % width]!
    rest := rest / width
  return values

/-- Makes the values smaller for as long as the statement stays false. -/
partial def shrink (watch : Watch) (spec : Spec) (check : Array Json → Verdict) (values : Array Json) :
    IO (Array Json) := do
  let stop := (← IO.monoMsNow) + searchLimit
  let seen ← IO.mkRef ({(Json.arr values).compress} : Std.HashSet String)
  let rec go (values : Array Json) (left : Nat) : IO (Array Json) := do
    let mut left := left
    for index in [0:values.size] do
      for value in smaller values[index]! do
        unless spec.allows value do continue
        let next := values.set! index value
        let key := (Json.arr next).compress
        let visited ← seen.get
        if visited.contains key then continue
        seen.set {}
        seen.set (visited.insert key)
        if left == 0 || (← IO.monoMsNow) > stop then return values
        left := left - 1
        if (← watch.evaluate fun _ => check next) == .fails then return ← go next left
    return values
  go values maxShrinks

/-- Looks for values for which the statement is false. With `untilMet`, only for values that meet its
conditions. -/
def search (watch : Watch) (spec : Spec) (check : Array Json → Verdict) (pools : Array (Array Json))
    (untilMet := false) : IO (Option (Array Json) × Nat × Nat) := do
  let stop := (← IO.monoMsNow) + searchLimit
  let mut matched := 0
  let mut tried := 0
  if pools.isEmpty || pools.any (·.isEmpty) then return (none, 0, 0)
  let count := min maxPairs (totalCombinations pools)
  let mut seen : Std.HashSet String := {}
  for index in [0:count] do
    if index % 16 == 0 && (← IO.monoMsNow) > stop then break
    let values := sample pools index
    let key := (Json.arr values).compress
    if seen.contains key then continue
    seen := seen.insert key
    match ← watch.evaluate fun _ => check values with
    | .unreadable => pure ()
    | .excluded => tried := tried + 1
    | .holds =>
      tried := tried + 1
      matched := matched + 1
      if untilMet then break
    | .fails => return (some (← shrink watch spec check values), tried + 1, matched + 1)
  return (none, tried, matched)

/-! ## Finding a proof -/

/-- The definitions of the project that the statement `type` reaches, in the order they are met. -/
partial def definitions (isProject : Name → Bool) (type : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut found := #[]
  let mut pending := type.getUsedConstants.toList
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name || !isProject name then continue
    seen := seen.insert name
    match env.find? name with
    | some (.defnInfo info) =>
      if env.isProjectionFn name || isAuxRecursor env name || (← isInstance name) then continue
      let user := (privateToUserName? name).getD name
      unless user.isInternalDetail || isMatcherCore env name || isNoConfusion env name do
        found := found.push name
      pending := pending ++ info.value.getUsedConstants.toList
    | some (.inductInfo info) =>
      if (match name with | .str _ "Reachable" => true | _ => false) then
        for ctor in info.ctors do
          if let some (.ctorInfo cinfo) := env.find? ctor then
            pending := pending ++ cinfo.type.getUsedConstants.toList
    | _ => continue
  return found

inductive StepKind where
  | list
  | reachable
  | other
  deriving BEq

structure StepVar where
  target : String
  kind : StepKind
  generalize : List String

structure Tactic where
  make : List String → String
  extra : List String := []

/-- The proofs to try, the shortest first. Each is a line of text that a person could have written,
made from the names of definitions to unfold. `recursive` holds the definitions that call themselves,
and `variables` the variables of the theorem on which an induction can go.
None uses `native_decide` or an axiom of its own: the caller checks the axioms of the result. -/
def tactics (isMachine : Bool) (recursive : List String) (variables : List StepVar) : List Tactic :=
  let list (names : List String) := if names.isEmpty then "" else s!" [{", ".intercalate names}]"
  let only (names : List String) := if names.isEmpty then "skip" else s!"simp only{list names} at *"
  let boolExtra := ["Bool.and_eq_true", "Bool.or_eq_true"]
  let listExtra := [
    "List.length_cons", "List.length_nil", "List.length_append",
    "List.map_cons", "List.map_nil", "List.filter_cons", "List.filter_nil",
    "List.foldl_cons", "List.foldl_nil", "List.foldr_cons", "List.foldr_nil"
  ]
  let machineExtra := if isMachine then ["runFrom", "step"] else []
  let unfoldAt (names : List String) :=
    if names.isEmpty then "skip"
    else "(" ++ "; ".intercalate (names.map (s!"try unfold {·} at *")) ++ ")"
  [ { make := fun names => s!"simp{list names}" },
    { make := fun names => s!"grind{list names}" },
    { make := fun names => s!"simp_all{list names}" },
    { make := fun _ => "omega" },
    { make := fun names => s!"(simp{list names}; try omega)" },
    { make := fun names => s!"simp{list names} <;> omega" },
    { make := fun names => s!"({only names}; repeat' split at *) <;> first | omega | grind | simp_all" },
    { make := fun names =>
        s!"(simp{list names} at *; repeat' split at *; all_goals (try simp_all; try omega))",
      extra := boolExtra },
    { make := fun names => s!"({only names}; all_goals (try omega))",
      extra := listExtra } ] ++
  (if isMachine then
    [ { make := fun names =>
          s!"(simp{list names} at *; repeat' split at *; all_goals (try simp_all; try omega))",
        extra := machineExtra },
      { make := fun names =>
          s!"({unfoldAt names}; repeat' split at *; all_goals (try omega); all_goals (try simp_all))" } ]
  else []) ++
  (recursive.take 2).map (fun function =>
    { make := fun names => s!"fun_induction {function} <;> grind{list names}" }) ++
  (recursive.take 2).map (fun function =>
    { make := fun names => s!"fun_induction {function} <;> simp_all{list names}" }) ++
  induction list machineExtra variables ++
  [ { make := fun _ => "rfl" },
    { make := fun _ => "decide" } ]
where
  induction (list : List String → String) (machineExtra : List String) (vars : List StepVar) :
      List Tactic :=
    let reach := (vars.filter (·.kind == .reachable)).take 2
    let lists := (vars.filter (·.kind == .list)).take 2
    let others := if reach.isEmpty && lists.isEmpty then (vars.filter (·.kind == .other)).take 1 else []
    (reach.flatMap fun v =>
      [ { make := fun names => s!"induction {v.target} <;> simp_all{list names}" },
        { make := fun names =>
            s!"(induction {v.target} <;> (try simp_all{list names}) <;> (repeat' split at *) <;> all_goals (try simp_all; try omega))",
          extra := machineExtra },
        { make := fun names => s!"cases {v.target} <;> simp_all{list names}" } ]) ++
    (lists.flatMap fun v =>
      (if v.generalize.isEmpty then [] else
        [ { make := fun names =>
              s!"induction {v.target} generalizing {" ".intercalate v.generalize} <;> simp_all{list names}" },
          { make := fun names =>
              s!"induction {v.target} generalizing {" ".intercalate v.generalize} <;> grind{list names}" } ]) ++
      [ { make := fun names =>
            s!"(induction {v.target} <;> (try simp_all{list names}) <;> (repeat' split at *) <;> all_goals (try simp_all; try omega))" },
        { make := fun names => s!"(induction {v.target} <;> simp{list names} <;> try omega)" },
        { make := fun names => s!"induction {v.target} <;> grind{list names}" } ]) ++
    (others.flatMap fun v =>
      (if v.generalize.isEmpty then [] else
        [ { make := fun names =>
              s!"induction {v.target} generalizing {" ".intercalate v.generalize} <;> grind{list names}" } ]) ++
      [ { make := fun names => s!"induction {v.target} <;> grind{list names}" },
        { make := fun names => s!"(induction {v.target} <;> simp_all{list names} <;> try omega)" } ])

/-- The induction variables of `type`: `Reachable` hypotheses (even anonymous), and recursive
non-`Prop` variables among the first `count` binders (lists and numbers). -/
def stepwise (type : Expr) (count : Nat) : MetaM (List StepVar) :=
  forallTelescope type fun variables _ => do
    let mut found := []
    for (var, index) in variables.zipIdx.toList do
      let varType ← whnf (← inferType var)
      let .const name _ := varType.getAppFn | continue
      let some (.inductInfo info) := (← getEnv).find? name | continue
      let user ← var.fvarId!.getUserName
      let isReachable := match name with | .str _ "Reachable" => true | _ => false
      if isReachable then
        let target ← if !user.hasMacroScopes then
            pure (toString user)
          else
            let short := toString (← unresolveNameGlobal name)
            let args := List.replicate varType.getAppArgs.size "_"
            pure (if args.isEmpty then s!"‹{short}›" else s!"‹{short} {" ".intercalate args}›")
        found := { target, kind := .reachable, generalize := [] } :: found
      else if index < count && info.isRec && !(← isProp varType) && !user.hasMacroScopes then
        let kind := if name == ``List then .list else .other
        let mut gen := []
        for other in variables.toList.take count do
          if other == var then continue
          let otherType ← inferType other
          if (← isProp otherType) || otherType.isSort then continue
          let otherUser ← other.fvarId!.getUserName
          if otherUser.hasMacroScopes || varType.containsFVar other.fvarId! then continue
          gen := toString otherUser :: gen
        found := { target := toString user, kind, generalize := gen.reverse } :: found
    return found.reverse

/-- The axioms that `verify` accepts. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def axiomsOf (env : Environment) (name : Name) : IO (Array Name) := do
  let context := { fileName := "<prove>", fileMap := default }
  return (← (collectAxioms name : CoreM _).toIO context { env }).1

inductive Attempt where
  /-- Lean accepts the text without a warning. -/
  | proved (step : Step)
  /-- Lean accepts the text with a warning, which fails the build. -/
  | warned (warning : String)
  | failed

/-- A theorem without a proof, in its file. -/
structure Goal where
  watch : Watch
  spec : Spec
  source : String
  input : Parser.InputContext
  before : Command.State
  parser : Parser.ModuleParserState
  name : Name
  /-- The bytes of the proof to replace, and whether `by` stands before them. -/
  start : String.Pos.Raw
  stop : String.Pos.Raw
  hasBy : Bool

def Goal.replaced (goal : Goal) (tactic : String) : String :=
  String.Pos.Raw.extract goal.source 0 goal.start ++ (if goal.hasBy then tactic else s!"by {tactic}") ++
    String.Pos.Raw.extract goal.source goal.stop goal.source.rawEndPos

/-- Reads the theorem again with `tactic` as its proof. -/
def Goal.attempt (goal : Goal) (tactic : String) (limit : Nat) : IO Attempt := do
  let input := Parser.mkInputContext (goal.replaced tactic) goal.input.fileName
  let step ← step input goal.before goal.parser (some (goal.watch, limit))
  unless step.errors.isEmpty && !step.usesSorry do return .failed
  let some name := declared? step.after.env goal.name | return .failed
  let axioms ← axiomsOf step.after.env name
  unless axioms.all standardAxioms.contains do return .failed
  match step.warnings[0]? with
  | some (_, warning) => return .warned warning
  | none => return .proved step

/-- Drops the names that `make` does not need, so that the proof says what it uses and Lean has no
unused one to warn about. -/
def Goal.reduce (goal : Goal) (make : List String → String) (names : List String) (stop : Nat) :
    IO (String × Attempt) := do
  let mut kept := names
  let limit := (stop - (← IO.monoMsNow)) / 2
  if !names.isEmpty then
    for name in names.reverse do
      if (← IO.monoMsNow) + 1000 > stop then break
      let fewer := kept.filter (· != name)
      match ← goal.attempt (make fewer) (min limit 2000) with
      | .failed => pure ()
      | _ => kept := fewer
  return (make kept, ← goal.attempt (make kept) tacticLimit)

/-- Tries the tactics one after the other. Also returns the last warning about a proof that would
hold. -/
def Goal.prove (goal : Goal) (names recursive : List String) (variables : List StepVar)
    (manyVariables : Bool) :
    IO (Option (String × Step) × Option (String × String)) := do
  let stop := (← IO.monoMsNow) + theoremLimit
  let mut warned := none
  for tactic in tactics goal.spec.machine recursive variables do
    let makes := if manyVariables
      then [tactic.make, fun all => "intros; " ++ tactic.make all]
      else [tactic.make]
    let allNames := names ++ tactic.extra.filter (!names.contains ·)
    for make in makes do
      let now ← IO.monoMsNow
      if now ≥ stop then break
      let limit := min tacticLimit (stop - now)
      match ← goal.attempt (make allNames) limit with
      | .failed => continue
      | first =>
        if let .proved step := first then
          if allNames.length ≤ 1 && tactic.extra.isEmpty then
            return (some (make allNames, step), none)
        let (text, last) ← goal.reduce make allNames stop
        match last, first with
        | .proved step, _ => return (some (text, step), none)
        | _, .proved step => return (some (make allNames, step), none)
        | .warned warning, _ | _, .warned warning => warned := some (text, warning)
        | _, _ => pure ()
  return (none, warned)

/-! ## The commands of a spec -/

private def optional (name : String) (value : Option String) : List (String × Json) :=
  value.toList.map fun text => (name, .str text)

/-- Runs `code` where the declarations of `state` are known. -/
def inScope (state : Command.State) (options : Options) (code : MetaM α) : IO (Except String α) := do
  let scope := state.scopes.head!
  let context := { fileName := "<prove>", fileMap := default, options, currNamespace := scope.currNamespace
                   openDecls := scope.openDecls, initHeartbeats := ← IO.getNumHeartbeats }
  match ← (code.run'.toIO context { env := state.env, ngen := { namePrefix := `_prove } }).toBaseIO with
  | .ok (result, _) => return .ok result
  | .error error => return .error error.toString

/-- Whether the kernel accepts that `name` is false for the values written as `written`. -/
def refutes (watch : Watch) (state : Command.State) (name : Name) (written : List String) : IO Bool := do
  if written.isEmpty || written.any (·.isEmpty) then return false
  let values := " ".intercalate (written.map (s!"({·})"))
  let text := s!"example : ¬ (type_of% @{name}) := fun rule => absurd (rule {values}) (by decide +kernel)"
  let step ← step (Parser.mkInputContext text "<prove>") state {} (some (watch, tacticLimit))
  return step.errors.isEmpty && !step.usesSorry

/-- The values to try for each variable. A value of another type would only take the place of one that
Lean can read. -/
unsafe def pools (spec : Spec) (options : Options) (state : Command.State) (types : Array Expr) :
    IO (Array (Array Json)) :=
  types.mapM fun type => do
    let found := pool spec type
    match ← inScope state options (decodes spec.machine? type) with
    | .ok check => return found.filter check
    | .error _ => return found

/-- What the search says about a theorem. -/
inductive Searched where
  | false (fields : List (String × Json))
  | nothing (tried matched : Nat)
  | impossible (reason : String)

unsafe def searchFor (watch : Watch) (spec : Spec) (options : Options) (state : Command.State)
    (name : Name) (type : Expr) : IO Searched := do
  if spec.search == .none then return .impossible "the model did not finish in time"
  let compiled ← inScope state options (compile spec.machine? type).run
  let (check, types) ← match compiled with
    | .ok (.ok compiled) => pure compiled
    | .ok (.error reason) | .error reason => return .impossible reason
  let (found, tried, matched) ← search watch spec check (← pools spec options state types)
  let some values := found
    | return if tried == 0 then .impossible "it has no values to try" else .nothing tried matched
  let (failing?, written) ← match ← inScope state options (explain spec.machine? type values).run with
    | .ok (.ok explained) => pure explained
    | _ => pure (none, [])
  let isState (type : Expr) := spec.machine && type.isConstOf (spec.module ++ `State)
  let isInput (type : Expr) := type.isConstOf (spec.module ++ `SpecInput)
  let mut fields : List (String × Json) := [("values", .arr values), ("tried", tried), ("matched", matched),
    ("reached", types.any isState)]
  if let some index := types.findIdx? isInput then
    fields := ("input", values[index]!) :: fields
    if let .ok (some model) ← inScope state options (model? spec.module) then
      if let .ok output ← watch.evaluate fun _ => model values[index]! then
        fields := ("model", output) :: fields
  if let some { text, left, right } := failing? then
    fields := ("part", .str text) :: ("left", .str left) :: ("right", .str right) :: fields
  let kernel ← refutes watch state name written
  return .false (("kernel", kernel) :: fields)

/-! ## What a proved theorem says -/

/-- What `verify` says about a theorem whose proof holds. -/
inductive Judgement where
  | fine
  | empty (reason : String)
  | unknown (reason : String)

/-- The part of the message of the vacuity check after the name of the theorem `name`, or `none` for
a line about another one. -/
private def reasonFor? (name : Name) (line : String) : Option String := do
  let json ← (Json.parse line).toOption
  let text ← (← (json.getObjVal? "message").toOption).getStr?.toOption
  (text.dropPrefix? s!"VACUOUS_THM:{name}:").map (·.toString)

/-- Runs `check` of the vacuity check of `verify`, which prints what it refuses, and returns the lines.
`lemmas` are the theorems before this one in the file that have a proof. -/
def refusals (state : Command.State) (options : Options) (isProject : Environment → Name → Bool)
    (spec : Spec) (lemmas : Array Name) (check : Vacuity.Context → MetaM Unit) :
    IO (Except String (List String)) := do
  let env := state.env
  let said ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let before ← IO.setStdout (IO.FS.Stream.ofBuffer said)
  let ended ← try
      inScope state options <| withTheReader Core.Context
          ({ · with maxHeartbeats := 0, currNamespace := .anonymous, openDecls := [] }) do
        let some context ← Vacuity.Context.new spec.module (fun name => env.contains name && isProject env name) spec.machine
          | throwError "no arbitrary function can take the place of the model"
        -- An imported theorem without a proof is no reason for anything.
        let imported ← context.lemmas.filterM fun name => return !(← axiomsOf env name).contains ``sorryAx
        check { context with lemmas := imported ++ lemmas }
    finally discard <| IO.setStdout before
  let lines := (String.fromUTF8? (← said.get).data).getD "" |>.splitOn "\n"
  return ended.map fun _ => lines

/-- Whether a theorem mentions a function that recurses. The vacuity check uses such theorems. -/
def isLemma (state : Command.State) (options : Options) (isProject : Name → Bool) (name : Name) : IO Bool := do
  let some info := state.env.find? name | return false
  let found ← inScope state options <| info.type.getUsedConstants.anyM fun used =>
    pure (isProject used) <&&> isRecursiveDefinition used
  return found matches .ok true

/-- Whether some input should meet the conditions among the variables of `type`. A statement that
ends in `False` says that none does. -/
partial def wantsInput (type : Expr) (conditional := false) : MetaM Bool := do
  let type := type.consumeMData
  let .forallE name domain body _ := type | return conditional && !type.isConstOf ``False
  let conditional ← pure conditional <||> isProp domain
  withLocalDeclD name domain fun var => wantsInput (body.instantiate1 var) conditional

/-- What one `theorem` command holds now. -/
inductive Standing where
  | proved | sorry | incomplete | broken (line : Nat) (error : String) | depends | warned (line : Nat) (warning : String)

def standing (step : Step) (isLonely : Bool) (name : Name) : IO Standing := do
  if let some (line, error) := step.errors[0]? then return .broken line error
  if isLonely then return .sorry
  if step.usesSorry then return .incomplete
  let some name := declared? step.after.env name | return .broken 0 "Lean did not add it"
  let axioms ← axiomsOf step.after.env name
  if axioms.contains ``sorryAx then return .depends
  match step.warnings[0]? with
  | some (line, warning) => return .warned line warning
  | none => return .proved

def Standing.fields : Standing → List (String × Json)
  | .proved => [("standing", "proved")]
  | .sorry => [("standing", "sorry")]
  | .incomplete => [("standing", "incomplete")]
  | .depends => [("standing", "depends")]
  | .broken line error => [("standing", "broken"), ("line", line), ("message", .str error)]
  | .warned line warning => [("standing", "warned"), ("line", line), ("message", .str warning)]

/-- The number of variables in front of the colon of a theorem. -/
partial def written (binders : Syntax) : Nat :=
  binders.getArgs.foldl (init := 0) fun count binder =>
    if binder.isIdent then count + 1
    else if binder.isOfKind ``Parser.Term.instBinder then count + 1
    else count + binder[1].getNumArgs

/-- What the program could do for a theorem. -/
private def helped (what : String) : String × Json := ("help", .str what)

structure Reader where
  watch : Watch
  spec : Spec
  options : Options
  isProject : Environment → Name → Bool

def Reader.begin (reader : Reader) (name : Name) (phase : String) : IO Unit :=
  reader.watch.emit "begin" [("module", .str reader.spec.module.toString),
    ("theorem", .str name.toString), ("phase", .str phase)]

/-- What the search may use for `name`. -/
def Reader.limits (reader : Reader) (name : Name) : Spec :=
  match reader.spec.limited.find? (·.1 == name) with
  | some (_, search) => { reader.spec with search }
  | none => reader.spec

/-- Whether `verify` accepts what the public theorem `name` says. The proof has to be in `state`, and
must not rest on a `sorry`. -/
def Reader.judge (reader : Reader) (state : Command.State) (lemmas : Array Name) (name : Name) :
    IO Judgement := do
  let { spec, options, isProject, .. } := reader
  -- A private theorem is a helper, and `verify` lets it say anything.
  let some info := state.env.find? name | return .fine
  if isTrivial info.type then
    return .empty "its conclusion holds by its form alone, such as `True` or `x = x`"
  unless spec.compiled do return .fine
  let unknown (reason : String) := Judgement.unknown s!"Bluffproof could not check what it says: {reason}"
  if spec.unjudged.contains name then return unknown "the memory limit was reached"
  reader.begin name "meaning"
  match ← refusals state options isProject spec lemmas (·.checkTheorem name info.type) with
  | .error reason => return unknown reason
  | .ok lines => return match lines.findSome? (reasonFor? name) with
    | some reason => .empty reason
    | none => .fine

/-- For a theorem with a proof: how many inputs were tried until one met its conditions. -/
unsafe def Reader.conditions (reader : Reader) (state : Command.State) (name : Name) (type : Expr) :
    IO (List (String × Json)) := do
  let { watch, options, .. } := reader
  let spec := reader.limits name
  if spec.search == .none then return []
  unless (← inScope state options (wantsInput type)) matches .ok true do return []
  reader.begin name "search"
  let .ok (.ok (check, types)) ← inScope state options (compile spec.machine? type).run | return []
  let (_, tried, matched) ← search watch spec check (← pools spec options state types) (untilMet := true)
  return if tried == 0 then [] else [("tried", tried), ("matched", matched)]

private def Judgement.fields : Judgement → List (String × Json)
  | .fine => []
  | .empty reason => [helped "empty", ("judgement", .str reason)]
  | .unknown reason => [helped "unjudged", ("judgement", .str reason)]

/-- Reports a theorem with a proof in the file. -/
unsafe def Reader.accept (reader : Reader) (state : Command.State) (lemmas : Array Name) (name : Name)
    (base : List (String × Json)) : IO Unit := do
  -- The caller still has what an earlier run said about it.
  if reader.spec.known.any (·.1 == name) then return
  let fields ← match declared? state.env name >>= state.env.find? with
    | none => pure []
    | some info => match ← reader.judge state lemmas name with
      | .fine => reader.conditions state name info.type
      | judgement => pure judgement.fields
  let help := if fields.any (·.1 == "help") then [] else [helped "none"]
  reader.watch.emit "theorem" (base ++ help ++ fields)

/-- Looks again at the rules, once every theorem of the file is known: two may say the same, and the
vacuity check of `verify` may use a theorem that stands after the one it looks at. `accepted` holds
the theorems with a proof, and how many of `lemmas` stood before each. -/
def Reader.settle (reader : Reader) (state : Command.State) (lemmas : Array Name)
    (accepted : Array (Name × Nat)) : IO Unit := do
  let { watch, spec, options, isProject } := reader
  unless spec.compiled && !spec.unmodeled do return
  let refuse (name : Name) (reason : String) := watch.emit "empty"
    [("module", .str spec.module.toString), ("theorem", .str name.toString), ("message", .str reason)]
  let late ← (lemmas.zipIdx).filterM fun (name, _) => isLemma state options (isProject state.env) name
  for (name, count) in accepted do
    if late.any (·.2 ≥ count) then
      if let .empty reason ← reader.judge state lemmas name then refuse name reason
  let rules := spec.rules.filter fun name => state.env.contains name && !spec.unstated.contains name
  if let .ok lines ← refusals state options isProject spec #[] (·.checkRules rules) then
    for name in rules do
      if let some reason := lines.findSome? (reasonFor? name) then refuse name reason

/-- Helps with a theorem that has no proof. Returns the source with the proof it found, and the state
after it. -/
unsafe def Reader.help (reader : Reader) (goal : Goal) (declaration : Syntax) (now : Step)
    (standing : Standing) (lemmas : Array Name) (moved : Nat → Nat) : IO (Option (String × Step)) := do
  let { watch, spec, options, isProject } := reader
  let base := [("module", .str spec.module.toString), ("theorem", .str goal.name.toString),
    ("at", ((goal.input.fileMap.toPosition (declaration[1].getPos?.getD 0)).line : Json))] ++ standing.fields
  let report (fields : List (String × Json)) := watch.emit "theorem" (base ++ fields)
  if spec.unstated.contains goal.name then
    report [helped "unstated"]
    return none
  let some name := declared? now.after.env goal.name | do report [helped "none"]; return none
  let some info := now.after.env.find? name | do report [helped "none"]; return none
  let line := (goal.input.fileMap.toPosition goal.start).line
  let found (text : String) (step : Step) (known : List (String × Json)) := do
    report ([helped "found", ("proof", .str text), ("proofLine", line), ("start", moved goal.start.byteIdx),
      ("stop", moved goal.stop.byteIdx), ("by", goal.hasBy)] ++ known)
    return some (goal.replaced text, step)
  -- The caller still has what an earlier run said about this theorem.
  if let some (_, proof?) := spec.known.find? (·.1 == goal.name) then
    let some text := proof? | return none
    let .proved step ← goal.attempt text tacticLimit | report [helped "none"]; return none
    return ← found text step []
  let spec := reader.limits goal.name
  reader.begin goal.name "search"
  let searched ← searchFor watch spec options now.after name info.type
  let wantsInput := (← inScope now.after options (wantsInput info.type)) matches .ok true
  let known := match searched with
    | .false fields => fields
    | .nothing tried matched => ("tried", tried) :: if wantsInput then [("matched", matched)] else []
    | .impossible reason => [("unsearched", .str reason)]
  if searched matches .false _ then
    report (helped "false" :: known)
    return none
  if spec.skip.contains goal.name then
    report (helped "stopped" :: known)
    return none
  reader.begin goal.name "tactics"
  let reached ← inScope now.after options do
    (← definitions (isProject now.after.env) info.type).toList.mapM fun name =>
      return (toString (← unresolveNameGlobal name), ← isRecursiveDefinition name)
  let reached := reached.toOption.getD []
  let names := reached.map (·.1)
  let recursive := reached.filterMap fun (name, isRecursive) => if isRecursive then some name else none
  let count := written declaration[1][2][0]
  let variables := (← inScope now.after options (stepwise info.type count)).toOption.getD []
  let more := info.type.getForallBinderNames.length > count
  match ← goal.prove names recursive variables more with
  | (some (text, step), _) =>
    match ← reader.judge step.after lemmas goal.name with
    | .fine => found text step known
    | judgement =>
      report (judgement.fields ++ known)
      return none
  | (none, some (text, warning)) =>
    report ([helped "warned", ("proof", .str text), ("warning", .str warning)] ++ known)
    return none
  | _ =>
    report (helped "none" :: known)
    return none

/-- Compares the model with the scenarios, once `evaluate` is known. -/
unsafe def Reader.scenarios (reader : Reader) (state : Command.State) : IO Unit := do
  let { watch, spec, options, .. } := reader
  if spec.scenarios.isEmpty || spec.search == .none then return
  let .ok (some model) ← inScope state options (model? spec.module) | return
  watch.emit "begin" [("module", .str spec.module.toString), ("phase", "scenarios")]
  let results ← spec.scenarios.mapM fun input => do
    return match ← watch.evaluate fun _ => model input with
      | .ok output => output
      | .error _ => .null
  watch.emit "scenarios" [("module", .str spec.module.toString), ("results", .arr results)]

/-- Reads the commands of a spec up to the first one that is neither a theorem nor an example and
does not hold. -/
unsafe def Reader.run (reader : Reader) (input : Parser.InputContext) (state : Command.State)
    (parser : Parser.ModuleParserState) : IO Unit := do
  let { watch, spec, .. } := reader
  let module := ("module", .str spec.module.toString)
  let mut input := input
  let mut source := spec.source
  let mut state := state
  let mut parser := parser
  let mut compared := false
  let mut lemmas := #[]
  let mut accepted := #[]
  -- The bytes that proofs added to the text so far, and the bytes they took out of it.
  let mut added := 0
  let mut removed := 0
  repeat
    let now ← step input state parser
    let command := now.command
    if command.isOfKind ``Parser.Command.eoi then break
    let theorem? := theorem? command
    if !compared && (theorem?.isSome || isExample command) then
      compared := true
      reader.scenarios state
    if let some declaration := theorem? then
      let name := fullName state.scopes.head! declaration
      let lonely := lonelySorry? declaration
      let standing ← standing now lonely.isSome name
      let line : String × Json := ("at", (input.fileMap.toPosition (declaration[1].getPos?.getD 0)).line)
      if standing matches .proved then
        reader.accept now.after lemmas name ([module, ("theorem", .str name.toString), line] ++ standing.fields)
        accepted := accepted.push (name, lemmas.size)
        lemmas := lemmas ++ (declared? now.after.env name).toArray
      else if standing matches .warned .. | .depends then
        watch.emit "theorem" ([module, ("theorem", .str name.toString), line, helped "none"] ++ standing.fields)
      else if spec.unmodeled then
        watch.emit "theorem" ([module, ("theorem", .str name.toString), line, helped "unmodeled"] ++ standing.fields)
      else
        let body := lonely.map (·.1) |>.getD declaration[1][3]
        let goal : Goal := {
          watch, spec, source, input, before := state, parser, name
          start := body.getPos?.getD 0, stop := body.getTailPos?.getD 0
          hasBy := lonely.any (·.2) }
        let isWhole := lonely.isSome
        let goal := if isWhole then goal else { goal with
          -- Only to try a proof in place of the one that does not hold. The caller does not write it.
          start := declaration[1][3][1].getPos?.getD 0, stop := declaration[1][3].getTailPos?.getD 0 }
        let (more, less) := (added, removed)
        if let some (text, step) ← reader.help goal declaration now standing lemmas (· + less - more) then
          if isWhole then
            accepted := accepted.push (name, lemmas.size)
            lemmas := lemmas ++ (declared? step.after.env name).toArray
            added := added + text.utf8ByteSize
            removed := removed + source.utf8ByteSize
            source := text
            input := Parser.mkInputContext source input.fileName
            state := step.after
            parser := step.parser
            continue
    else if let some (line, error) := now.errors[0]? then
      let kind := if isExample command then "example" else "broken"
      watch.emit kind [module, ("line", (line : Nat)), ("message", .str error)]
      unless isExample command do return
    else if now.usesSorry then
      let line := (input.fileMap.toPosition (command.getPos?.getD 0)).line
      watch.emit "broken" [module, ("line", line), ("message", "this definition uses `sorry`")]
      return
    else if let some (line, warning) := now.warnings[0]? then
      watch.emit "warning" [module, ("line", (line : Nat)), ("message", .str warning)]
    if Parser.isTerminalCommand command then break
    state := now.after
    parser := now.parser
  reader.settle state lemmas accepted
  watch.emit "done" [module]

/-- The modules that the last spec imported. Most specs import the same ones, and Lean does not give
the memory of an import back. -/
abbrev Imported := IO.Ref (Option (String × Environment))

/-- Finds a module that no library holds among `modules` and those they import. Lake did not build
it, so its compiled file can come from an older source. Fails when one of the modules is a path. It
reads them as data, because loading a module runs its initializers. -/
partial def strayImport? (input : Input) (modules : Array Name) : IO (Option Name) := do
  let mut pending := modules
  let mut seen : NameSet := {}
  while let some module := pending.back? do
    pending := pending.pop
    if seen.contains module then continue
    seen := seen.insert module
    requireModuleName module
    if (← SearchPath.findModuleWithExt [input.toolchainLib] "olean" module).isSome then continue
    unless input.libraryModules.contains module do return module
    let (data, _) ← readModuleData (← findOLean module)
    pending := pending ++ data.imports.map (·.module)
  return none

unsafe def runSpec (watch : Watch) (input : Input) (imported : Imported) (spec : Spec) : IO Unit := do
  let context := Parser.mkInputContext spec.source spec.file
  let (header, parser, messages) ← Parser.parseHeader context
  let fail (line : Nat) (message : String) :=
    watch.emit "broken" [("module", .str spec.module.toString), ("line", line), ("message", .str message)]
  if let some error := messages.toList.find? (·.severity matches .error) then
    return ← fail error.pos.line (← error.data.toString)
  enableInitializersExecution
  let imports := HeaderSyntax.imports header
  let key := toString (repr imports)
  let env ← try
      match ← known? key with
      | some env => pure env
      | none =>
        if let some stray ← strayImport? input (imports.map (·.module)) then
          return ← watch.emit "stray" [("module", .str spec.module.toString), ("import", jsonName stray)]
        load imports key
    catch error => return ← fail 1 error.toString
  let env := env.setMainModule spec.module
  let fromToolchain ← env.header.moduleNames.mapM fun module => do
    requireModuleName module
    return (← SearchPath.findModuleWithExt [input.toolchainLib] "olean" module).isSome
  let isProject (env : Environment) (name : Name) : Bool := match env.getModuleIdxFor? name with
    | some index => !(fromToolchain[index.toNat]?.getD true)
    | none => env.contains name
  let state := Command.mkState env {} input.options
  { watch, spec, options := input.options, isProject : Reader }.run context state parser
where
  known? (key : String) : IO (Option Environment) :=
    return (← imported.get).bind fun (known, env) => if known == key then some env else none
  load (imports : Array Import) (key : String) : IO Environment := do
    let env ← importModules imports input.options (loadExts := true)
    imported.set (some (key, env))
    return env

end Prove

unsafe def main (args : List String) : IO UInt32 := do
  let [path, output] := args | throw <| IO.userError "expected an input and an output file"
  let input ← Prove.readInput path
  searchPathRef.set (input.toolchainLib :: input.projectLibs)
  let watch := { output := ← IO.FS.Handle.mk output .append, evaluating := ← IO.mkRef none, cancel := ← IO.mkRef none }
  discard <| IO.asTask (prio := .dedicated) watch.guard
  let imported ← IO.mkRef none
  let mut first := true
  for spec in input.specs do
    -- A new process has all its memory again. The caller starts one for the specs that are left.
    if !first && (← Prove.memoryInUse) > Prove.memoryLimit / 2 then
      watch.emit "stopped" [("reason", .str "memory")]
      IO.Process.exit 3
    first := false
    Prove.runSpec watch input imported spec
  watch.emit "complete" []
  -- The guard still sleeps.
  IO.Process.exit 0
