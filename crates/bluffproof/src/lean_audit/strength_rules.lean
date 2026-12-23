/-! Whether the rules notice the faults of the strength score. For each fault that changes an answer,
this evaluates the theorems and examples of the module with the faulty model in the place of the
proven one.

A theorem that is false for some values contradicts the fault: nobody could have proven it about the
faulty model. The other answer is weaker. That no tried values contradict a fault does not show that
the theorems hold for it. So a statement, or a part of one, that Lean cannot evaluate leaves every
fault open that it could contradict.

An evaluation that runs out of steps gives a made-up value, so nothing here looks at it. Steps do not
depend on how busy the computer is, but only the functions of the model count them. Any other loop
ends at a limit of time, and a fault that such a limit concerns counts as not examined.

This starts when the score of the spec is complete, and nothing here can change that score. -/

open Lean Meta

namespace Strength

/-! ## The statements -/

/-- A public theorem of the module, or an example, which has no name. -/
private structure Claim where
  name : Name
  line : Nat
  type : Expr

/-- A claim, or a part of one, that cannot be evaluated. -/
private structure Unread where
  name : Name
  line : Nat
  /-- The definitions of the model that it is about. -/
  about : Array Name
  reason : String
  /-- Whether a limit of time is the reason. On another day there may be none. -/
  isLate : Bool := false

private abbrev Reading := StateT Elab.Command.State IO

private def elaborate (input : Parser.InputContext) (action : Elab.Command.CommandElabM α) :
    Reading (Except String α) := fun state => do
  let context := { fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none }
  match ← ((action.run context).run state).toBaseIO with
  | .ok (result, state) => return (.ok result, state)
  | .error error => return (.error (← error.toMessageData.toString), state)

/-- What `example ... : type` states. -/
private def exampleType (declaration : Syntax) : Elab.Command.CommandElabM Expr :=
  Elab.Command.liftTermElabM <| Elab.Term.withoutErrToSorry do
    let signature := declaration[1][1]
    Elab.Term.elabBinders signature[0].getArgs fun params => do
      let type ← Elab.Term.elabType signature[1][0][1]
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars (← mkForallFVars params type)

/-- The claims in one command. A command such as `open` changes what the next ones mean. -/
private partial def claimsIn (input : Parser.InputContext) (command : Syntax) :
    Reading (Array (Except Unread Claim)) := do
  let line := (input.fileMap.toPosition (command.getPos?.getD 0)).line
  if command.isOfKind ``Parser.Command.in then
    let before ← get
    discard <| elaborate input (Elab.Command.elabCommand command[0])
    let found ← claimsIn input command[2]
    set before
    return found
  if [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.open].contains
      command.getKind then
    discard <| elaborate input (Elab.Command.elabCommand command)
    return #[]
  if command[1].isOfKind ``Parser.Command.theorem then
    let scope := (← get).scopes.head!
    let name := command[1][1][0].getId
    let name := if (`_root_).isPrefixOf name then name.replacePrefix `_root_ .anonymous
      else scope.currNamespace ++ name
    -- A private theorem has another name.
    let some (.thmInfo info) := (← get).env.find? name | return #[]
    return #[.ok { name, line, type := info.type }]
  if command[1].isOfKind ``Parser.Command.example then
    match ← elaborate input (exampleType command) with
    | .ok type => return #[.ok { name := .anonymous, line, type }]
    | .error reason => return #[.error { name := .anonymous, line, about := #[], reason }]
  return #[]

/-- `env` counts as the environment of the module itself, where its private names are visible. -/
private def readClaims (env : Environment) (source : String) : IO (Array (Except Unread Claim)) := do
  let input := Parser.mkInputContext source "<module>"
  let (_, parser, _) ← Parser.parseHeader input
  let mut parser := parser
  let mut state := Elab.Command.mkState env {} {}
  let mut found := #[]
  repeat
    let scope := state.scopes.head!
    let context := { env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (command, next, _) := Parser.parseCommand input context parser {}
    parser := next
    if Parser.isTerminalCommand command then break
    let (claims, after) ← (claimsIn input command).run state
    found := found ++ claims
    state := after
  return found

/-! ## Evaluating a statement -/

/-- A statement as a function of the model and of its variables. -/
private structure Check where
  claim : Claim
  /-- The definitions of the model in it, which are the first arguments. -/
  models : Array Name
  /-- Definitions of the model that it uses only inside others. Their changes do not reach it. -/
  hidden : Array Name
  /-- Whether it gives a proof to the code of Lean. See `reliesOnProof`. -/
  reliesOnProof : Bool
  /-- The types of its variables, which are the other arguments. -/
  types : Array Expr
  /-- Returns 0 when a condition does not hold, 1 when the conclusion does, and 2 when it does not. -/
  code : Expr
  /-- A part of the conclusion that is left out of `code`. -/
  leftOut? : Option String
  /-- The fields of the result that it mentions, and whether it uses a result as a whole. -/
  fields : Array Name
  whole : Bool

private structure Reader where
  isProject : Name → Bool
  model : Model
  /-- The types of the model's input and output. -/
  input : Expr
  output : Expr

/-- The definitions of the model that `names` lead to, and the other definitions on the way. -/
private def Reader.follow (reader : Reader) (names : Array Name) : MetaM (Array Name × Array Expr) := do
  let env ← getEnv
  let mut pending := names
  let mut seen : NameSet := {}
  let mut found := #[]
  let mut others := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name || !reader.isProject name then continue
    seen := seen.insert name
    if reader.model.definitions.contains name then found := found.push name
    else if let some (_, body) := bodyOf env name then
      pending := pending ++ body.getUsedConstants
      others := others.push body
  return (found, others)

private def Reader.reached (reader : Reader) (names : Array Name) : MetaM (Array Name) :=
  return (← reader.follow names).1

/-- Whether `body` gives a proof to code of Lean, which may use it to read an array without a look at
its size. A model that was compiled without its proofs can return a value for which the proof is
wrong, such as an index outside of the array. -/
private def Reader.reliesOnProof (reader : Reader) (body : Expr) : MetaM Bool := do
  let env ← getEnv
  let found ← IO.mkRef false
  discard <| Meta.transform body (pre := fun term => do
    if ← isProof term then return .done term
    if let some name := term.getAppFn.constName? then
      let isCode := !reader.isProject name && !(env.find? name matches none | some (.thmInfo _))
      if isCode && !(← isProp term) && (← term.getAppArgs.anyM isProof) then found.set true
    return .continue)
  found.get

/-- Puts the text of each definition that is a proposition in the place of its name. -/
private def Reader.unfold? (reader : Reader) (prop : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let names ← prop.getUsedConstants.filterM fun name => do
    let some (.defnInfo info) := env.find? name | return false
    pure (reader.isProject name) <&&> forallTelescope info.type (fun _ type => return type.isProp)
      <&&> return !(← isRecursiveDefinition name)
  if names.isEmpty then return none
  return some (← zetaReduce (← Core.betaReduce (← deltaExpand prop names.contains)))

/-- `prop`, as far unfolded as it takes, with the instance that decides it. -/
private partial def Reader.decide? (reader : Reader) (prop : Expr) (fuel : Nat := 8) :
    MetaM (Option (Expr × Expr)) := do
  let instance? ← try synthInstance? (mkApp (mkConst ``Decidable) prop) catch _ => pure none
  if let some instance' := instance? then return some (prop, instance')
  if fuel == 0 then return none
  let some unfolded ← reader.unfold? prop | return none
  reader.decide? unfolded (fuel - 1)

/-- The parts of a conclusion that Lean can decide, and the others. -/
private partial def Reader.parts (reader : Reader) (prop : Expr) (fuel : Nat := 8) :
    MetaM (Array (Expr × Expr) × Array Expr) := do
  let prop := prop.consumeMData.headBeta
  if let some decided ← reader.decide? prop then return (#[decided], #[])
  if let some (left, right) := prop.and? then
    let (left, right) := (← reader.parts left fuel, ← reader.parts right fuel)
    return (left.1 ++ right.1, left.2 ++ right.2)
  if fuel > 0 then
    if let some unfolded ← reader.unfold? prop then return ← reader.parts unfolded (fuel - 1)
  return (#[], #[prop])

/-- Whether `type` starts with `∀ item ∈ items`. -/
private def isOverItems (type : Expr) : Bool :=
  type.isForall && type.bindingBody!.isForall && type.bindingBody!.bindingDomain!.isAppOf ``Membership.mem

/-- Introduces the variables and conditions of a statement. It leaves `∀ item ∈ items, ...`, which Lean
can decide as a whole. It could also decide `∀ n ≤ limit, ...`, but one number after the other. -/
private partial def Reader.introduce (reader : Reader) (type : Expr) (next : Array Expr → Expr → MetaM α)
    (vars : Array Expr := #[]) : MetaM α := do
  let type := type.consumeMData.headBeta
  let .forallE name domain body info := type | next vars type
  if !vars.isEmpty && isOverItems type && (← reader.decide? type).isSome then return ← next vars type
  withLocalDecl name.eraseMacroScopes info domain fun var =>
    reader.introduce (body.instantiate1 var) next (vars.push var)

private def clipped (expr : Expr) : MetaM String := do
  let text := " ".intercalate <| (← shown expr).splitToList (·.isWhitespace) |>.filter (· != "")
  return if text.length ≤ 120 then s!"`{text}`" else s!"`{text.take 120}...`"

/-- What a statement says about the result of `evaluate`: the fields it reads, and whether it uses a
result as a whole. -/
private partial def Reader.fieldsIn (reader : Reader) (env : Environment) (term : Expr) : Array Name × Bool :=
  let isCall (term : Expr) := term.isAppOf reader.model.evaluate
  let join (a b : Array Name × Bool) := (a.1 ++ b.1.filter (!a.1.contains ·), a.2 || b.2)
  let output := reader.output.getAppFn.constName?.getD .anonymous
  let rec go (term : Expr) : Array Name × Bool := match term with
    | .proj type index value =>
      if type == output && isCall value then
        join (#[(getStructureFields env output)[index]?.getD .anonymous], false) (args value)
      else go value
    | .app .. =>
      let field? := do
        let name ← term.getAppFn.constName?
        guard (name.getPrefix == output && env.isProjectionFn name && isCall (← term.getAppArgs.back?))
        return .mkSimple name.getString!
      match field? with
      | some field => join (#[field], false) (args term.appArg!)
      | none => if isCall term then join (#[], true) (args term) else join (go term.getAppFn) (args term)
    | .lam _ type body _ | .forallE _ type body _ => join (go type) (go body)
    | .letE _ type value body _ => join (go type) (join (go value) (go body))
    | .mdata _ body => go body
    | .const name _ => (#[], name == reader.model.evaluate)
    | _ => (#[], false)
  go term
where
  args (term : Expr) : Array Name × Bool := Id.run do
    let mut found := (#[], false)
    for arg in term.getAppArgs do
      let (fields, whole) := reader.fieldsIn env arg
      found := (found.1 ++ fields.filter (!found.1.contains ·), found.2 || whole)
    return found

/-- Turns `term` into a function of the definitions `names`. -/
private def overModels (names : Array Name) (term : Expr) : MetaM Expr := do
  let env ← getEnv
  let types ← names.mapM fun name => do
    let some info := env.find? name | throwError "{name} does not exist"
    unless info.levelParams.isEmpty do throwError "{name} has universe parameters"
    return (name.eraseMacroScopes, info.type)
  withLocalDeclsDND types fun params => mkLambdaFVars params <| term.replace fun
    | .const name _ => (names.idxOf? name).map (params[·]!)
    | _ => none

private def Reader.check (reader : Reader) (claim : Claim) : MetaM (Except String Check) := do
  let nat := mkConst ``Nat
  let one : Level := .succ .zero
  let type ← zetaReduce (← Core.betaReduce claim.type)
  reader.introduce type fun vars conclusion => do
    let (decided, others) ← reader.parts conclusion
    if decided.isEmpty then return .error s!"Lean has no way to decide {← clipped conclusion}"
    let leftOut? ← others[0]?.mapM fun part => return s!"Lean has no way to decide {← clipped part}"
    let mut code := mkRawNatLit 1
    for (prop, instance') in decided.reverse do
      code := mkApp5 (mkConst ``ite [one]) nat prop instance' code (mkRawNatLit 2)
    let conditions ← vars.filterM (isProof ·)
    for condition in conditions.reverse do
      let type ← inferType condition
      let some (prop, instance') ← reader.decide? type
        | return .error s!"Lean has no way to decide the condition {← clipped type}"
      let no := .lam `_ (mkNot prop) (mkRawNatLit 0) .default
      code := mkApp5 (mkConst ``dite [one]) nat prop instance' (← mkLambdaFVars #[condition] code) no
    let values := vars.filter (!conditions.contains ·)
    code ← mkLambdaFVars values code
    let used := code.getUsedConstants
    let (models, rest) := used.partition reader.model.definitions.contains
    let (fields, whole) := reader.fieldsIn (← getEnv) type
    let (hidden, others) ← reader.follow rest
    return .ok {
      claim, models, hidden, leftOut?, fields, whole
      reliesOnProof := ← (others.push code).anyM reader.reliesOnProof
      types := ← values.mapM (inferType ·), code := (← overModels models code) }

/-- Adds what Lean's own library leaves out: whether two results of a decoder or a parser are equal. -/
private def withEquality (env : Environment) : IO Environment := do
  let context := Parser.mkInputContext "deriving instance DecidableEq for Except" "<strength>"
  let state ← Elab.IO.processCommands context {} (Elab.Command.mkState env {} {})
  -- A newer library may have it.
  return if state.commandState.messages.hasErrors then env else state.commandState.env

/-! ## Values for the variables -/

/-- A list of all values of type `target` in `value`. -/
private partial def gather (isProject : Name → Bool) (target value : Expr) (depth : Nat := 5) : MetaM (Option Expr) := do
  let type ← whnfR (← inferType value)
  if ← isDefEq type target then return some (← mkListLit target [value])
  if depth == 0 then return none
  let inItems (items : Expr) : MetaM (Option Expr) := do
    let some item := (← whnfR (← inferType items)).getAppArgs[0]? | return none
    withLocalDeclD `item item fun var => do
      let some found ← gather isProject target var (depth - 1) | return none
      return some (← mkAppM ``List.flatMap #[← mkLambdaFVars #[var] found, items])
  let some name := type.getAppFn.constName? | return none
  if name == ``List then return ← inItems value
  if name == ``Array then return ← inItems (← mkAppM ``Array.toList #[value])
  if name == ``Option then return ← inItems (← mkAppM ``Option.toList #[value])
  if name == ``String && target.isConstOf ``Char then return some (← mkAppM ``String.toList #[value])
  unless isStructure (← getEnv) name && (isProject name || name == ``Prod) do return none
  let mut found := none
  for field in getStructureFields (← getEnv) name do
    let part ← mkProjection value field
    if ← isProof part then continue
    let some more ← gather isProject target part (depth - 1) | continue
    if let some all := found then found := some (← mkAppM ``List.append #[all, more]) else found := some more
  return found

/-- Values of `type` that do not depend on an input. -/
private def constants (type : Expr) (numbers : Array Int) (texts : Array String) : MetaM (List Expr) := do
  let some name := type.constName? | return []
  let naturals := (numbers.filter (· ≥ 0)).toList.map Int.toNat
  if name == ``Nat then return ((0 :: 1 :: naturals).eraseDups).map mkNatLit
  if name == ``Bool then return [mkConst ``false, mkConst ``true]
  if name == ``String then return ("" :: texts.toList).map mkStrLit
  let some info := enum? (← getEnv) name | return []
  return info.ctors.map (mkConst ·)

/-- A function from an input and its result to the values to try for a variable of `type`. -/
private def Reader.pool (reader : Reader) (type : Expr) (numbers : Array Int) (texts : Array String) :
    MetaM (Except String Expr) :=
  withLocalDeclD `input reader.input fun input => withLocalDeclD `output reader.output fun output => do
    let found := #[← gather reader.isProject type input, ← gather reader.isProject type output].filterMap id
    let fixed ← constants type numbers texts
    let mut lists := found
    unless fixed.isEmpty do lists := lists.push (← mkListLit type fixed)
    let some first := lists[0]? | return .error s!"no input holds a value of the type {← clipped type}"
    let all ← (lists.extract 1).foldlM (fun all more => mkAppM ``List.append #[all, more]) first
    return .ok (← mkLambdaFVars #[input, output] all)

/-! ## Running the statements -/

/-- How many values to try for a variable, combinations for one input, and combinations in all. -/
private def maxValues : Nat := 40
private def maxCombinations : Nat := 24
private def maxTried : Nat := 1200
/-- How many inputs to take, half of them the shortest, and to make from the one that shows a fault. -/
private def maxInputs : Nat := 400
private def maxNear : Nat := 40
/-- How many evaluations of a statement, or for a fault, may run out of steps. -/
private def maxUnfinished : Nat := 3
/-- In milliseconds: for one evaluation, which only a statement that loops reaches, and for a spec. -/
private def maxWait : Nat := 5000
private def maxTotal : Nat := 20000

private structure Runner where
  check : Check
  run : Value
  /-- The statement about the unchanged model. -/
  base : Value
  /-- The function that finds the values of each variable, or `none` for one that is an input. -/
  pools : Array (Option Value)
  /-- Leaves out large numbers, because a function may take as many steps as its argument says. -/
  onlySmall : Bool
  tried : Array (Array Value)
  /-- Whether some combination meets the conditions. -/
  isMet : Bool

private unsafe def apply (function : Value) (args : Array Value) : Value :=
  args.foldl (fun function arg => (unsafeCast function : Value → Value) arg) function

@[noinline] private unsafe def applied (function : Value) (args : Array Value) : BaseIO Value :=
  return apply function args

private structure Clock where
  /-- When the time for the spec is over. -/
  stop : Nat
  /-- How many threads wait after their last step. -/
  stopped : IO.Ref Nat
  /-- Whether a thread was left behind that still runs. -/
  isLate : IO.Ref Bool

/-- Counts the evaluations of a thread, and is `none` once nobody waits for it. -/
private abbrev Ticks := IO.Ref (Option Nat)

private inductive Timed (α : Type) where
  | done (result : α)
  /-- It ran out of steps in a place where no value can stand for the result. -/
  | waits
  | late

/-- Runs `action` in a thread of its own. Gives up when one evaluation takes longer than `maxWait`, or
when the time for the spec is over. -/
private def Clock.run (clock : Clock) (action : Ticks → IO α) : IO (Timed α) := do
  if (← IO.monoMsNow) > clock.stop then return .late
  IO.stdGenRef.set ⟨1, 1⟩
  let ticks : Ticks ← IO.mkRef (some 0)
  let task ← IO.asTask (prio := .dedicated) (action ticks)
  let mut last := some 0
  let mut since ← IO.monoMsNow
  let mut polls := 0
  while !(← IO.hasFinished task) do
    -- A thread that was left behind can raise the flag too.
    if (← isWaiting) && !(← clock.isLate.get) then
      clock.stopped.modify (· + 1)
      return .waits
    let now ← IO.monoMsNow
    let count ← ticks.get
    if count != last then
      last := count
      since := now
    if now > since + maxWait || now > clock.stop then
      ticks.set none
      clock.isLate.set true
      return .late
    polls := polls + 1
    if polls > 200 then IO.sleep 1
  return .done (← IO.ofExcept (← IO.wait task))

/-- Runs one evaluation with `maxSteps`. `none` when it ran out of them, or when a changed model relied on
something that no longer holds: its result is made up then. The flag of `counted` is shared with threads
that were left behind and can clear it, so the steps of this thread must agree. -/
@[specialize] private def evaluated (ticks : Ticks) (action : BaseIO α) : IO (Option α) := do
  if (← ticks.modifyGet fun count => (count, count.map (· + 1))).isNone then
    throw <| IO.userError "nobody waits for this"
  let result? ← counted maxSteps action
  let failed ← hasFailed
  let used ← IO.getNumHeartbeats
  return if failed || used > maxSteps * 1000 then none else result?.map (·.1)

/-- Values for the variables of a statement, from one input, its result, and other inputs. -/
private unsafe def Runner.combinations (runner : Runner) (call : Value × Value) (others : Array Value) :
    Array (Array Value) := Id.run do
  let several := (runner.pools.filter (·.isNone)).size > 1
  let choices : Array (Array Value) := (runner.pools.zip runner.check.types).map fun
    | (some pool, type) =>
      let values : List Value := unsafeCast (apply pool #[call.1, call.2])
      let small (value : Value) : Bool := (unsafeCast value : Nat) < 100
      let values := if runner.onlySmall && type.isConstOf ``Nat then values.filter small else values
      (values.take maxValues).toArray
    | (none, _) => if several then #[call.1] ++ others else #[call.1]
  let total := choices.foldl (· * ·.size) 1
  let mut found := #[]
  for index in [0:min total maxCombinations] do
    -- The first ones are close to the input. The others are spread over all.
    let mut rest := if total ≤ maxCombinations || index < 4 then index else (index * 2654435761 + 12345) % total
    let mut args := #[]
    for values in choices do
      args := args.push values[rest % values.size]!
      rest := rest / values.size
    found := found.push args
  return found

/-- Compiles a term of the program itself. -/
private unsafe def compiled (env : Environment) (name : Name) (code : Expr) : IO (Except String (Value × Environment)) := do
  let added ← inEnvironment env do
    check code
    let type ← inferType code
    addDecl <| .defnDecl { name, levelParams := [], type, value := code, hints := .opaque, safety := .unsafe }
    compileDecls #[name]
  return do
    let (_, env) ← added
    return (← env.evalConst Value {} name, env)

private unsafe structure Rules where
  scored : Scored
  runners : Array Runner
  unread : Array Unread
  /-- The compiled definitions of the unchanged model. -/
  base : Std.HashMap Name Value
  clock : Clock
  /-- How many inputs the statements were tried with. -/
  inputs : Nat

@[noinline] private unsafe def valueOf (env : Environment) (name : Name) : BaseIO (Except String Value) :=
  return env.evalConst Value {} name

/-- The compiled copies of `names`. A definition without arguments is computed here. `none` when that
takes too many steps. -/
private unsafe def copies (env : Environment) (tag : String) (names : Array Name) (ticks : Ticks) :
    IO (Option (Std.HashMap Name Value)) := do
  let mut found := {}
  for name in names do
    let some (.ok value) ← evaluated ticks (valueOf env (copyName tag name)) | return none
    found := found.insert name value
  return some found

/-- The statement about a model, and about the unchanged one where `changed` has no other. It is an
action, because this already evaluates a statement without variables. -/
@[noinline] private unsafe def Runner.about (runner : Runner) (base changed : Std.HashMap Name Value) : BaseIO Value :=
  return apply runner.run <| runner.check.models.map fun name => (changed[name]? <|> base[name]?).getD none

/-- Whether a statement holds for some values, as in `Check.code`. `none` when that takes too many
steps. -/
private unsafe def verdict? (ticks : Ticks) (statement : Value) (args : Array Value) : IO (Option Nat) :=
  return (← evaluated ticks (applied statement args)).map (unsafeCast ·)

/-- Tries a statement with the unchanged model, for which it is proven, and keeps the values. Leaves out
those for which it takes too many steps. -/
private unsafe def Runner.prepare (runner : Runner) (base : Std.HashMap Name Value)
    (calls : Array (Value × Value)) (ticks : Ticks) : IO (Except String Runner) := do
  let tooLong := "its evaluation takes too many steps"
  let some statement ← evaluated ticks (runner.about base {}) | return .error tooLong
  let try' (onlySmall : Bool) : IO (Option (Except String Runner)) := do
    let runner := { runner with base := statement, onlySmall }
    let mut tried := #[]
    let mut isMet := false
    let mut unfinished := 0
    for index in [0:calls.size] do
      if tried.size ≥ maxTried || (runner.pools.isEmpty && index > 0) then break
      let near := (calls.extract (index - 4) (index + 5)).map (·.1)
      for args in runner.combinations calls[index]! near do
        match ← verdict? ticks statement args with
        | none =>
          unfinished := unfinished + 1
          if unfinished ≥ maxUnfinished then return none
        | some 2 => return some (.error "its evaluation disagrees with its proof")
        | some found =>
          isMet := isMet || found == 1
          tried := tried.push args
    if tried.isEmpty && unfinished > 0 then return none
    return some (.ok { runner with tried, isMet })
  return (← orElse (try' false) (try' true)).getD (.error tooLong)
where
  orElse (a b : IO (Option (Except String Runner))) : IO (Option (Except String Runner)) := do
    match ← a with
    | none => b
    | found => return found

/-- What the statements say about a fault. -/
private inductive Judgement where
  | contradicted
  /-- No statement contradicts it, but some could not be evaluated. -/
  | open
  /-- No tried values contradict it. These statements apply to the input that shows it. -/
  | accepted (applying : Array Runner)
  /-- It was not examined, because of a limit of time. -/
  | late

private unsafe def Judgement.name : Judgement → String
  | .contradicted => "contradicted"
  | .open => "unclear"
  | .accepted _ => "accepted"
  | .late => "outOfTime"

/-- The statements for one fault, and how many of their evaluations ran out of steps. -/
private structure Trial where
  ticks : Ticks
  unfinished : IO.Ref Nat

/-- As `verdict?`, for a statement about a changed model. Values that are too much for the unchanged
model say nothing about the fault, and count as those that do not meet the conditions. -/
private unsafe def Trial.verdict (trial : Trial) (runner : Runner) (statement : Value) (args : Array Value) :
    IO Nat := do
  if let some found ← verdict? trial.ticks statement args then return found
  if (← verdict? trial.ticks runner.base args).isSome then trial.unfinished.modify (· + 1)
  return 0

private unsafe def Trial.isOver (trial : Trial) : IO Bool := return (← trial.unfinished.get) ≥ maxUnfinished

private unsafe def Trial.fails (trial : Trial) (runner : Runner) (statement : Value) (tried : Array (Array Value)) :
    IO Bool := do
  for args in tried do
    if (← trial.verdict runner statement args) == 2 then return true
    if ← trial.isOver then return false
  return false

/-- `keepsProofs` is false for a changed model that was compiled without its proofs. -/
private unsafe def Rules.judge (rules : Rules) (site : Name) (keepsProofs : Bool) (changed : Std.HashMap Name Value)
    (call : Value × Value) (near : IO (Array (Value × Value))) (ticks : Ticks) : IO Judgement := do
  let affected := rules.scored.scoring.prepared.model.pathTo site
  let unread := rules.unread.filter (·.about.any affected.contains)
  let isUsable (check : Check) := !check.hidden.any affected.contains && (keepsProofs || !check.reliesOnProof)
  let concerned := rules.runners.filter fun { check, .. } => (check.models ++ check.hidden).any affected.contains
  let relevant := concerned.filter (isUsable ·.check)
  let isOpen := !unread.isEmpty || relevant.size < concerned.size
  let trial : Trial := { ticks, unfinished := ← IO.mkRef 0 }
  let mut statements := #[]
  for runner in relevant do
    match ← evaluated ticks (runner.about rules.base changed) with
    | some statement => statements := statements.push (runner, statement)
    | none => trial.unfinished.modify (· + 1)
  let mut applying := #[]
  for (runner, statement) in statements do
    for args in runner.combinations call #[] do
      let found ← trial.verdict runner statement args
      if found == 2 then return .contradicted
      if found == 1 && !(applying.any (·.check.claim.line == runner.check.claim.line)) then
        applying := applying.push runner
  if unread.any (·.isLate) then return .late
  if isOpen || (← trial.isOver) then return .open
  for (runner, statement) in statements do
    if ← trial.fails runner statement runner.tried then return .contradicted
    if ← trial.isOver then return .open
  let near ← near
  let inputs := #[call.1] ++ near.map (·.1)
  for (runner, statement) in statements do
    unless runner.pools.isEmpty do
      for call in near.push call do
        if ← trial.fails runner statement (runner.combinations call inputs) then return .contradicted
        if ← trial.isOver then return .open
  -- A model that does not answer is not one that the rules accept.
  return if (← trial.unfinished.get) > 0 then .open else .accepted applying

/-- As `probe?`, but certain also next to a thread that was left behind. -/
private unsafe def probed (ticks : Ticks) (model : Runnable) (input : Json) : IO (Option Probe) := do
  let probe? ← evaluated ticks do
    let probe? ← probe? model input
    return probe?.bind (·.toOption)
  return probe?.join

/-- The models' calls for inputs that differ from `input` in one value. -/
private unsafe def Rules.callsNear (rules : Rules) (input : Json) (ticks : Ticks) : IO (Array (Value × Value)) := do
  let { model, pool, .. } := rules.scored.scoring
  let changes := (places input).flatMap fun (path, value) =>
    ((pool.values input path value).take 12).map (replaceAt input path)
  let stride := changes.length / maxNear + 1
  let mut found := #[]
  for (changed, index) in changes.zipIdx do
    if index % stride == 0 then
      -- There is no call when the decoder refuses the input.
      found := found ++ ((← probed ticks model changed).bind (·.call?)).toArray
  return found

/-- Reads the statements and compiles them. -/
private unsafe def readRules (scored : Scored) (clock : Clock) : IO (Except String Rules) := do
  let { scoring, isProject, .. } := scored
  let { prepared, spec, .. } := scoring
  let model := prepared.model
  let some (.defnInfo evaluate) := prepared.source.find? model.evaluate | return .error "there is no model"
  let .forallE _ input output _ := evaluate.type | return .error "`evaluate` is not a function"
  let reader : Reader := { isProject, model, input, output }
  let base ← match ← clock.run (copies prepared.env "base" model.definitions) with
    | .done (some base) => pure base
    | .late => return .error "the definitions of the model take too long to evaluate"
    | _ => return .error "the definitions of the model take too many steps"
  -- The search for an input that shows a fault may not have needed them.
  let some variations ← leavable scoring.sharedVariations
    | clock.stopped.modify (· + 1)
      return .error "the model takes too many steps for one of the tried inputs"
  let compared := (scoring.fixed.map (·.2) ++ variations).filterMap (·.call?)
  let stride := (compared.size - maxInputs / 2) / (maxInputs / 2) + 1
  let calls := compared.zipIdx.filterMap fun (call, index) =>
    if index < maxInputs / 2 || index % stride == 0 then some call else none
  if calls.isEmpty then return .error "the decoder does not call `evaluate` once for each input"
  let (numbers, texts) := literals model prepared.source
  let mut rules : Rules := { scored, runners := #[], unread := #[], base, clock, inputs := calls.size }
  let mut env ← withEquality prepared.env
  let mut pools : Array (Expr × Except String Value) := #[]
  for claim in ← readClaims (prepared.source.setMainModule spec.module) spec.source do
    if (← IO.monoMsNow) > clock.stop then return .error "its statements take too long to evaluate"
    if (← clock.stopped.get) ≥ maxStopped then return .error "its statements take too many steps"
    let claim ← match claim with
      | .ok claim => pure claim
      | .error unread =>
        rules := { rules with unread := rules.unread.push { unread with about := model.definitions } }
        continue
    let named := match ← inEnvironment env (reader.reached claim.type.getUsedConstants) with
      | .ok (about, _) => about
      | .error _ => model.definitions
    if named.isEmpty then continue
    let skip (reason : String) (rules : Rules) (isLate := false) : Rules :=
      { rules with unread := rules.unread.push { name := claim.name, line := claim.line, about := named, reason, isLate } }
    let checked ← match ← inEnvironment env (reader.check claim) with
      | .ok (.ok checked, _) => pure checked
      | .ok (.error reason, _) | .error reason => rules := skip reason rules; continue
    let mut chosen := #[]
    let mut missing? := none
    for type in checked.types do
      if type == input then
        chosen := chosen.push none
        continue
      if !pools.any (·.1 == type) then
        let made ← match ← inEnvironment env (reader.pool type numbers texts) with
          | .ok (.ok code, _) => match ← compiled env (.num `Strength.pool pools.size) code with
            | .ok (pool, after) => env := after; pure (.ok pool)
            | .error error => pure (.error error)
          | .ok (.error reason, _) | .error reason => pure (.error reason)
        pools := pools.push (type, made)
      match (pools.find? (·.1 == type)).map (·.2) with
      | some (Except.ok pool) => chosen := chosen.push (some pool)
      | some (Except.error reason) => missing? := some reason
      | none => pure ()
    if let some reason := missing? then rules := skip reason rules; continue
    match ← compiled env (.num `Strength.statement claim.line) checked.code with
    | .error reason => rules := skip reason rules
    | .ok (run, after) =>
      env := after
      let runner : Runner := { check := checked, run, base := none, pools := chosen, onlySmall := false, tried := #[], isMet := false }
      match ← clock.run (runner.prepare base calls) with
      | .late => rules := skip "its evaluation takes too long" rules (isLate := true)
      | .waits => rules := skip "its evaluation takes too many steps" rules
      | .done (.error reason) => rules := skip reason rules
      | .done (.ok runner) =>
        rules := { rules with runners := rules.runners.push runner }
        if let some reason := checked.leftOut? then rules := skip reason rules
        else if !runner.isMet then rules := skip "no tried input meets its conditions" rules
  return .ok rules

private def Unread.json (unread : Unread) : Json := Json.mkObj <|
  [("line", toJson unread.line), ("reason", .str unread.reason)]
    ++ (if unread.name.isAnonymous then [] else [("theorem", jsonName unread.name)])

/-- Judges one fault, and prints it when the statements accept it. -/
private unsafe def Rules.judgeFault (rules : Rules) (fault : Shown) : IO Judgement := do
  let { scoring, faults, .. } := rules.scored
  let { prepared, spec, model, .. } := scoring
  let some (site, _, term) := faults[fault.index]? | return .open
  let tag := s!"fault{fault.index}"
  let env ← match fault.env? with
    | some env => pure env
    | none => match ← prepared.compile tag site term with
      | .done _ env => pure env
      | _ => return .open
  let some (decoder, _) := model.parts? | return .open
  let names := prepared.names (some site)
  let keepsProofs := names.all fun name => (env.find? (copyName tag name)).all fun info =>
    !((info.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``lcProof))
  -- A thread that was left behind can clear the flag that `hasFailed` reads.
  if !keepsProofs && (← rules.clock.isLate.get) then return .late
  let judged ← rules.clock.run fun ticks => do
    let some changed ← copies env tag names ticks | return none
    let some evaluate := changed[prepared.model.evaluate]? | return none
    let some probe ← probed ticks model fault.input | return none
    let some call := probe.call? | return none
    let some actual ← evaluated ticks (answer (decoder (unsafeCast evaluate)) fault.input) | return none
    return some (← rules.judge site keepsProofs changed call (rules.callsNear fault.input ticks) ticks, probe, actual)
  let (judgement, probe, actual) ← match judged with
    | .done (some judged) => pure judged
    | .late => return .late
    | _ => return .open
  if let .accepted applying := judgement then
    let applying := applying.filterMap fun { check, .. } =>
      if check.claim.name.isAnonymous then none else some <| Json.mkObj [
        ("theorem", jsonName check.claim.name), ("line", toJson check.claim.line),
        ("fields", toJson (check.fields.map (·.toString (escape := false)))), ("whole", toJson check.whole)]
    print "gap" [("spec", spec.id), ("index", fault.index), ("input", fault.input), ("model", parsed probe.expected),
      ("fault", actual.json), ("applying", .arr applying)]
  return judgement

/-- Checks the rules of one spec. Returns how many threads wait after their last step. -/
private unsafe def checkRules (scored : Scored) : IO Nat := do
  let id := scored.scoring.spec.id
  print "rules" [("spec", id)]
  let clock : Clock := { stop := (← IO.monoMsNow) + maxTotal, stopped := ← IO.mkRef 0, isLate := ← IO.mkRef false }
  match ← readRules scored clock with
  | .error reason => print "unruled" [("spec", id), ("reason", .str reason)]
  | .ok rules =>
    for fault in scored.shown do
      if (← clock.stopped.get) ≥ maxStopped then break
      -- The caller leaves this fault out when it ends the process.
      print "checking" [("spec", id), ("index", fault.index)]
      let judgement ← if (← IO.monoMsNow) > clock.stop then pure .late else rules.judgeFault fault
      print "judged" [("spec", id), ("index", fault.index), ("result", .str judgement.name)]
    print "ruled" [("spec", id), ("inputs", rules.inputs), ("unread", .arr (rules.unread.map (·.json)))]
  if ← clock.isLate.get then
    -- The thread that still runs shares its flag with the score of the next spec.
    print "restart" [("spec", id)]
    IO.Process.exit 0
  clock.stopped.get

unsafe def run : List String → IO UInt32 := runWith checkRules

end Strength
