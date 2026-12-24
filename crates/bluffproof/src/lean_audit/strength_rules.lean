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
  /-- Whether other claims say the same, one for each call of `evaluate`. See `Reader.forms`. -/
  hasExact : Bool := false
  /-- Whether it is known for which values of its variables it calls `evaluate` with a given input. -/
  isSolved : Bool := true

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

/-- The public theorems of `module`, with those of a command such as `mutual` and those that a command of
the project makes, and the lines on which something with a name starts. What Lean adds on its own has no
place in the source. -/
private def theoremsOf (module : Name) : MetaM (Array Claim × Array Nat) := do
  let env ← getEnv
  let some index := env.getModuleIdx? module | throwError "the module {module} is missing"
  let mut found := #[]
  let mut lines := #[]
  for name in env.header.moduleData[index]!.constNames do
    let some info := env.find? name | continue
    let some ranges ← findDeclarationRanges? name | continue
    lines := lines.push ranges.range.pos.line
    if isPrivateName name then continue
    if (info matches .thmInfo _) || (← isProp info.type) then
      found := found.push { name, line := ranges.range.pos.line, type := info.type }
  return (found.qsort (·.line < ·.line), lines)

/-- The examples in one command. A command such as `open` changes what the next ones mean. `named` holds the
lines on which a definition or theorem starts, and `isPart` says that this is only a part of a command. -/
private partial def examplesIn (input : Parser.InputContext) (named : Array Nat) (command : Syntax)
    (isPart : Bool := false) : Reading (Array (Except Unread Claim)) := do
  let lineAt (position? : Option String.Pos.Raw) := (input.fileMap.toPosition (position?.getD 0)).line
  let line := lineAt command.getPos?
  if command.isOfKind ``Parser.Command.in then
    let before ← get
    discard <| elaborate input (Elab.Command.elabCommand command[0])
    let found ← examplesIn input named command[2]
    set before
    return found
  if [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.open].contains
      command.getKind then
    discard <| elaborate input (Elab.Command.elabCommand command)
    return #[]
  if command.isOfKind ``Parser.Command.declaration then
    unless command[1].isOfKind ``Parser.Command.example do return #[]
    match ← elaborate input (exampleType command) with
    | .ok type => return #[.ok { name := .anonymous, line, type }]
    | .error reason => return #[.error { name := .anonymous, line, about := #[], reason }]
  if isPart || command.getKind.getRoot == `Lean then
    return (← command.getArgs.mapM (examplesIn input named (isPart := true))).flatten
  -- A command of the project can make an example, which leaves no trace.
  if named.any fun start => line ≤ start && start ≤ lineAt command.getTailPos? then return #[]
  return #[.error { name := .anonymous, line, about := #[], reason := s!"`{command.getKind}` is not a command of Lean" }]

/-- `env` counts as the environment of the module itself, where its private names are visible. -/
private def readClaims (env : Environment) (module : Name) (source : String) :
    IO (Array (Except Unread Claim)) := do
  let ((theorems, named), _) ← IO.ofExcept <| (← inEnvironment env (theoremsOf module)).mapError IO.userError
  let input := Parser.mkInputContext source "<module>"
  let (_, parser, _) ← Parser.parseHeader input
  let mut parser := parser
  let mut state := Elab.Command.mkState env {} {}
  let mut found := theorems.map .ok
  repeat
    let scope := state.scopes.head!
    let context := { env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (command, next, _) := Parser.parseCommand input context parser {}
    parser := next
    if Parser.isTerminalCommand command then break
    let (examples, after) ← (examplesIn input named command).run state
    found := found ++ examples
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
  /-- Whether each of them has only a few values, which are all tried. -/
  areFinite : Array Bool
  /-- The places of the variables with which it calls `evaluate`. -/
  calls : Array Nat
  /-- Whether `calls` are all places from which an input gets into `evaluate`. Other claims can have some
  of them, as in `Reader.forms`. -/
  hasAllCalls : Bool
  /-- Returns 0 when a condition does not hold, 1 when the conclusion does, and 2 when it does not. When
  the condition is only about the variable in the place `n`, it returns `3 + n` in place of 0. -/
  code : Expr
  /-- A part of the conclusion that is left out of `code`. -/
  leftOut? : Option String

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

private def hasItems : Name := `Strength.hasItems

/-- Whether `body` gives a proof to code of Lean, which may use it to read an array without a look at
its size. A model that was compiled without its proofs can return a value for which the proof is
wrong, such as an index outside of the array. -/
private def Reader.reliesOnProof (reader : Reader) (body : Expr) : MetaM Bool := do
  let env ← getEnv
  let found ← IO.mkRef false
  discard <| Meta.transform body (pre := fun term => do
    if ← isProof term then return .done term
    if let some name := term.getAppFn.constName? then
      -- `opened?` makes such a condition, and `Reader.check` tests it.
      if term.isApp && [``List.head, ``Option.get].contains name then
        let proof := term.appArg!.getAppArgs.back?.getD term.appArg!
        if ← pure proof.isFVar <&&> return (← proof.fvarId!.getUserName) == hasItems then return .continue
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

private def isSize (limit : Expr) : Bool :=
  [``List.length, ``Array.size, ``String.length].any limit.isAppOf

/-- Whether `type` starts with `∀ item ∈ items` or `∀ place, place < items.length`. -/
private def isOverItems (type : Expr) : Bool := Id.run do
  let .forallE _ _ (.forallE _ range _ _) _ := type | return false
  return range.isAppOf ``Membership.mem || (range.isAppOf ``LT.lt && range.getAppArgs.back?.any isSize)

/-- `∀ item, found = some item → ...` as `∀ item ∈ found, ...`, which is the same. -/
private def overOption (type : Expr) : Expr := Id.run do
  let .forallE name domain (.forallE condition (mkApp3 _ _ found (.app (.app (.const ``Option.some levels) _) (.bvar 0))) body info') info := type
    | return type
  if found.hasLooseBVar 0 then return type
  let items := mkApp5 (.const ``Membership.mem (levels ++ levels)) domain (.app (.const ``Option levels) domain)
    (.app (.const ``Option.instMembership levels) domain) found (.bvar 0)
  return .forallE name domain (.forallE condition items body info') info

/-- Introduces the variables and conditions of a statement. It leaves those of `isOverItems`, which Lean can
decide as a whole. It could also decide `∀ n ≤ limit, ...`, but a limit can be large. -/
private partial def Reader.introduce (reader : Reader) (type : Expr) (next : Array Expr → Expr → MetaM α)
    (vars : Array Expr := #[]) (all : Bool := false) : MetaM α := do
  let type := overOption type.consumeMData.headBeta
  let .forallE name domain body info := type | next vars type
  if !all && !vars.isEmpty && isOverItems type && (← reader.decide? type).isSome then return ← next vars type
  withLocalDecl name.eraseMacroScopes info domain fun var =>
    reader.introduce (body.instantiate1 var) next (vars.push var) all

private def clipped (expr : Expr) : MetaM String := do
  let text := " ".intercalate <| (← shown expr).splitToList (·.isWhitespace) |>.filter (· != "")
  return if text.length ≤ 120 then s!"`{text}`" else s!"`{text.take 120}...`"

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

/-- The arguments of the calls of `evaluate` in `terms` that are the same for all values of the variables
inside of them, and whether `terms` have no other calls. -/
private def Reader.callsIn (reader : Reader) (terms : Array Expr) : MetaM (Array Expr × Bool) := do
  let found ← IO.mkRef #[]
  let areAll ← IO.mkRef true
  for term in terms do
    term.forEach' fun part => do
      if part.isAppOfArity reader.model.evaluate 1 && !part.hasLooseBVars then
        found.modify fun found => if found.contains part.appArg! then found else found.push part.appArg!
        -- The argument can have a call as well, but the constant itself is no other one.
        part.appArg!.forEach' fun part => do
          if part.isConstOf reader.model.evaluate then areAll.set false
          return true
        return false
      if part.isConstOf reader.model.evaluate then areAll.set false
      return true
  return (← found.get, ← areAll.get)

/-- The variables `vars` as parts of one value, where `shape` is that value. -/
private structure Match where
  /-- What takes the place of a variable, or of a field of one. -/
  parts : Array (Expr × Expr) := #[]
  /-- The variables that `parts` replaces. -/
  replaced : Array Expr := #[]
  /-- Those of them of which `parts` has only fields. -/
  opened : Array Expr := #[]
  conditions : Array Expr := #[]

private def Match.apply (found : Match) (term : Expr) : Expr :=
  term.replace fun part => (found.parts.find? (·.1 == part)).map (·.2)

/-- For a shape such as `item :: rest` or `some item`: when `value` has it, and given a proof of that, the
parts of `value` with their shapes. -/
private def opened? (value shape : Expr) : MetaM (Option (Expr × (Expr → MetaM (List (Expr × Expr))))) := do
  let holds (test result : Name) : MetaM Expr := do mkEq (← mkAppM test #[value]) (mkConst result)
  match shape.getAppFnArgs with
  | (``List.nil, _) => return some (← holds ``List.isEmpty ``true, fun _ => return [])
  | (``Option.none, _) => return some (← holds ``Option.isNone ``true, fun _ => return [])
  | (``Option.some, #[_, item]) =>
    return some (← holds ``Option.isSome ``true, fun proof => return [(← mkAppM ``Option.get #[value, proof], item)])
  | (``List.cons, #[_, item, rest]) =>
    return some (← holds ``List.isEmpty ``false, fun proof => do
      let proof ← mkAppM ``Iff.mp #[← mkAppOptM ``List.isEmpty_eq_false_iff #[none, value], proof]
      return [(← mkAppM ``List.head #[value, proof], item), (← mkAppM ``List.tail #[value], rest)])
  | _ => return none

/-- Looks for values of `vars` with which each shape is equal to its value. Fails when there may be others. -/
private partial def Reader.matching (reader : Reader) (vars : Array Expr) (pending : List (Expr × Expr))
    (next : Match → MetaM (Option α)) (found : Match := {}) (later : List (Expr × Expr) := []) : MetaM (Option α) := do
  let isOpen (term : Expr) := (found.apply term).hasAnyFVar fun id => vars.contains (.fvar id)
  let (value, shape) :: pending := pending
    | let some (value, shape) := later[0]? | next found
      if later.any (isOpen ·.2) then return none
      let same ← mkEq value (found.apply shape)
      if (← reader.decide? same).isNone then return none
      withLocalDeclD `same same fun condition =>
        reader.matching vars [] next { found with conditions := found.conditions.push condition } (later.drop 1)
  let shape := shape.consumeMData
  if ← isProof shape then return ← reader.matching vars pending next found later
  if vars.contains shape && !found.replaced.contains shape then
    let found := { found with parts := found.parts.push (shape, value), replaced := found.replaced.push shape }
    return ← reader.matching vars pending next found later
  -- In `{ input with ... }`, the other fields are those of `input`.
  if let some whole := (shape.getAppFn.constName?.bind (← getEnv).getProjectionFnInfo?).bind fun _ => shape.getAppArgs.back? then
    if vars.contains whole && !found.parts.any fun (part, _) => part == shape || part == whole then
      let isNew := !found.opened.contains whole
      let found := { found with
        parts := found.parts.push (shape, value)
        replaced := if isNew then found.replaced.push whole else found.replaced
        opened := if isNew then found.opened.push whole else found.opened }
      return ← reader.matching vars pending next found later
  if let some (condition, partsOf) ← opened? value shape then
    return ← withLocalDeclD hasItems condition fun condition => do
      let found := { found with conditions := found.conditions.push condition }
      reader.matching vars ((← partsOf condition) ++ pending) next found later
  let env ← getEnv
  if let some (.ctorInfo ctor) := shape.getAppFn.constName?.bind env.find? then
    if isStructure env ctor.induct && shape.getAppNumArgs == ctor.numParams + ctor.numFields then
      let fields := (getStructureFields env ctor.induct).zip (shape.getAppArgs.extract ctor.numParams)
      let more ← fields.mapM fun (field, shape) => return (← mkProjection value field, shape)
      return ← reader.matching vars (more.toList ++ pending) next found later
  reader.matching vars pending next found (later ++ [(value, shape)])

/-- Makes each variable of `found.opened` a whole value again. A field without a value is a new variable. -/
private partial def Match.filled (found : Match) (next : Match → Array Expr → MetaM (Option α))
    (added : Array Expr := #[]) : MetaM (Option α) := do
  let some whole := found.opened.back? | next found added
  let type ← whnfR (← inferType whole)
  let env ← getEnv
  let some name := type.getAppFn.constName? | return none
  let some (.ctorInfo ctor) := (getStructureLike? env name).bind env.find? | return none
  let start := mkAppN (mkConst ctor.name type.getAppFn.constLevels!) type.getAppArgs
  let rec fill (fields : List Name) (value : Expr) (found : Match) (added : Array Expr) : MetaM (Option α) := do
    let field :: fields := fields
      | { found with parts := found.parts.push (whole, value), opened := found.opened.pop }.filled next added
    let part ← mkProjection whole field
    if let some (_, known) := found.parts.find? (·.1 == part) then
      return ← fill fields (mkApp value known) found added
    let .forallE _ domain _ _ ← whnfR (← inferType value) | return none
    withLocalDeclD field domain fun var =>
      fill fields (mkApp value var) { found with parts := found.parts.push (part, var) } (added.push var)
  fill (getStructureFields env name).toList start found added
where
  getStructureLike? (env : Environment) (name : Name) : Option Name :=
    if isStructure env name then some (getStructureCtor env name).name else none

/-- Whether Lean accepts `proof` as one of `form → original`, whatever the definitions of the model are. -/
private def Reader.accepts (reader : Reader) (form original proof : Expr) : MetaM Bool := do
  let claimed := .forallE `form form original .default
  let names := reader.model.definitions.filter fun name => [claimed, proof].any (·.getUsedConstants.contains name)
  let term ← instantiateMVars (.letE `proven claimed proof (mkConst ``True) false)
  if term.hasFVar || term.hasMVar then return false
  isTypeCorrect (← overModels names term)

/-- A statement as one about the input of `call`, which is one of its calls of `evaluate`. For example,
`∀ a b, (evaluate { a, b }).sum = a + b` becomes `∀ input, (evaluate input).sum = input.a + input.b`. `none`
when that is not possible, or when Lean does not accept that it implies the statement. -/
private def Reader.overInput? (reader : Reader) (vars values : Array Expr) (conclusion call : Expr) :
    MetaM (Option Expr) :=
  withLocalDeclD `input reader.input fun input =>
    reader.matching values [(input, call)] fun found => found.filled fun found added => do
      let rest := vars.filter (!found.replaced.contains ·)
      let body := (← mkForallFVars rest conclusion).replace fun part => if part == call then some input else none
      let mut type ← mkForallFVars found.conditions (found.apply body)
      -- From the last one, because the type of a variable can mention others.
      let mut fields := #[]
      for var in added.reverse do
        if type.hasAnyFVar (· == var.fvarId!) then
          type ← mkForallFVars #[var] type
          fields := #[(found.parts.find? (·.2 == var)).map (·.1)] ++ fields
      type ← mkForallFVars #[input] type
      if type.hasFVar || !(← isTypeCorrect type) then return none
      -- For the values that the variables have, each condition about the shape of the input is `a = a`.
      let mut args := #[]
      let mut left := type
      for arg? in #[some call] ++ fields ++ found.conditions.map (fun _ => none) ++ rest.map some do
        let .forallE _ domain next _ := left | return none
        let some arg := arg? <|> (domain.eq?.map fun (type, _, value) =>
          mkApp2 (mkConst ``Eq.refl [domain.getAppFn.constLevels![0]!]) type value) | return none
        args := args.push arg
        left := next.instantiate1 arg
      let proof ← withLocalDeclD `form type fun form => do mkLambdaFVars (#[form] ++ vars) (mkAppN form args)
      return if ← reader.accepts type (← mkForallFVars vars conclusion) proof then some type else none

/-- A proof of `place < items.length`, for a `condition` such as `items[place]? = some item` that implies it.
`items[place]? = none` does not. -/
private def inside? (condition items place : Expr) : MetaM (Option Expr) := do
  let found := (← inferType condition).getAppFnArgs
  let ofSome (condition : Expr) : MetaM Expr := do mkAppM ``Classical.choose #[← mkAppM ``getElem_of_getElem? #[condition]]
  let proof ← try
      match found with
      | (``Membership.mem, #[_, _, _, _, item]) =>
        ofSome (← mkExpectedTypeHint condition (← mkEq (← mkAppM ``getElem? #[items, place]) (← mkAppM ``Option.some #[item])))
      | (``Eq, #[_, left, _]) =>
        if left.isAppOf ``Option.isSome then mkEqMP (← mkAppM ``isSome_getElem? #[items, place]) condition
        else if left.isAppOf ``Option.some then ofSome (← mkEqSymm condition)
        else ofSome condition
      | _ => return none
    catch _ => return none
  let type ← Core.betaReduce (← instantiateMVars (← inferType proof))
  unless type.isAppOfArity ``LT.lt 4 && type.appFn!.appArg! == place && isSize type.appArg! do return none
  return some (← mkExpectedTypeHint proof type)

/-- Adds `place < items.length` for each condition about `items[place]?` that implies it, and gives `next`
the proofs as well. -/
private partial def withPlaces (conditions : List Expr) (next : Array Expr → Array Expr → MetaM α)
    (found proofs : Array Expr := #[]) : MetaM α := do
  let condition :: conditions := conditions | next found proofs
  let term? := (← instantiateMVars (← inferType condition)).find? fun term =>
    term.isAppOfArity ``getElem? 7 && term.appArg!.isFVar && !term.hasLooseBVars
  let some term := term? | withPlaces conditions next found proofs
  let some proof ← inside? condition term.appFn!.appArg! term.appArg! | withPlaces conditions next found proofs
  withLocalDeclD `inside (← inferType proof) fun inside =>
    withPlaces conditions next (found.push inside) (proofs.push proof)

/-- A statement whose variables other than the input stand for an item or a place of a list, for the content
of an option, or for a given value, with each next to the condition that says so. Lean can then try all
of their values. `none` when there are other variables, or when Lean does not accept that it implies the
statement. -/
private def Reader.overItems? (reader : Reader) (type : Expr) : MetaM (Option Expr) :=
  reader.introduce (all := true) type fun own conclusion => do
  withPlaces (← own.filterM (isProof ·)).toList fun places proofs => do
    let env ← getEnv
    let vars := own ++ places
    let isValue ← vars.mapM fun var => return !(← isProof var)
    let values := (vars.zip isValue).filterMap fun (var, isValue) => if isValue then some var else none
    let (calls, _) ← reader.callsIn ((← vars.mapM (inferType ·)).push conclusion)
    let some input := values.find? calls.contains | return none
    if values.size == 1 then return none
    let first := values.filterM fun var =>
      pure (var == input) <||> return ((← inferType var).constName?.bind (enum? env)).isSome
    -- With what takes the place of a variable.
    let mut order : Array (Expr × Option Expr) := (← first).map (·, none)
    let mut left := vars.filter fun var => !order.any (·.1 == var)
    repeat
      let isKnown (term : Expr) := !term.hasAnyFVar fun id => left.contains (.fvar id)
      let ready ← left.filterM fun var => pure (!values.contains var) <&&> return isKnown (← inferType var)
      if !ready.isEmpty then
        order := order ++ ready.map (·, none)
        left := left.filter (!ready.contains ·)
        continue
      let mut found? := none
      for var in left do
        if values.contains var then continue
        if let some (value, source, isEqual) := meaning? (← inferType var) then
          if values.contains value && left.contains value && isKnown source then
            found? := some (var, value, source, isEqual)
            break
      let some (condition, value, source, isEqual) := found? | break
      left := left.filter fun var => var != condition && var != value
      let same ← mkEqRefl source
      order := order ++ if isEqual then #[(value, some source), (condition, some same)]
        else #[(value, none), (condition, none)]
    unless left.isEmpty do return none
    let type ← order.foldrM (init := conclusion) fun (var, value?) type => match value? with
      | some value => return type.replaceFVar var value
      | none => mkForallFVars #[var] type
    if type.hasFVar || !(← isTypeCorrect type) then return none
    let proof ← withLocalDeclD `form type fun form => do
      let proof ← mkFreshExprMVar conclusion
      let mut goal := proof.mvarId!
      let mut known : FVarSubst := {}
      for (var, value?) in order do
        if value?.isNone || values.contains var then continue
        let equal := (known.get var.fvarId!).fvarId!
        let replaced ← try substCore goal equal (symm := true) (fvarSubst := known)
          catch _ => substCore goal equal (fvarSubst := known)
        (known, goal) := replaced
      let args := order.filterMap fun (var, value?) => if value?.isNone then some (known.get var.fvarId!) else none
      goal.assign (mkAppN (known.get form.fvarId!) args)
      let proof := (← instantiateMVars proof).replaceFVars places proofs
      mkLambdaFVars (#[form] ++ own) proof
    return if ← reader.accepts type (← mkForallFVars own conclusion) proof then some type else none
where
  /-- The variable that a condition is about, what gives its values, and whether that is the only one. -/
  meaning? (condition : Expr) : Option (Expr × Expr × Bool) :=
    match condition.getAppFnArgs with
    | (``Membership.mem, #[_, _, _, items, item]) => some (item, items, false)
    | (``LT.lt, #[_, _, place, limit]) => if isSize limit then some (place, limit, false) else none
    | (``Eq, #[_, left, right]) =>
      if right.isAppOfArity ``Option.some 2 && right.appArg!.isFVar then some (right.appArg!, left, false)
      else if right.isFVar then some (right, left, true)
      else if left.isFVar then some (left, right, true)
      else none
    | _ => none

/-- The statements to evaluate for a claim. There is one for each call of `evaluate`, in which a variable
stands for the input of that call. The claim itself stays, because it can contradict a fault as well.

A form that holds for an input has to mean that the claim holds for it too, or a wrong warning is possible.
So each change of a statement is one of these:

* `overInput?` puts the parts of the input in the place of variables, and `overItems?` sorts the variables
  and conditions, adds the bound of a place, and removes a variable with a given value. For each statement
  Lean checks a proof that the form implies the claim, for any model. Without one, the form is not used.
* `introduce` reads `found = some item` as `item ∈ found`, `parts` splits a conjunction, and `unfold?` puts a
  definition in the place of its name. These have the same meaning by definition. `unread` has the parts of a
  conjunction that Lean cannot decide.
* `check` tests the conditions in another order, which changes no result. -/
private def Reader.forms (reader : Reader) (claim : Claim) : MetaM (Array Claim) := do
  let attempt (action : MetaM (Option Expr)) : MetaM (Option Expr) := try action catch _ => return none
  let type ← zetaReduce (← Core.betaReduce claim.type)
  reader.introduce type fun vars conclusion => do
    let values ← vars.filterM fun var => return !(← isProof var)
    if values.isEmpty then return #[claim]
    let (calls, areAll) ← reader.callsIn ((← vars.mapM (inferType ·)).push conclusion)
    let (direct, others) := calls.partition values.contains
    let found ← others.mapM fun call => attempt (reader.overInput? vars values conclusion call)
    let isSolved := areAll && found.all (·.isSome)
    let mut forms := #[]
    for form in found.filterMap id do
      forms := forms.push { claim with type := (← attempt (reader.overItems? form)).getD form }
    let claim := { claim with isSolved }
    if direct.isEmpty then return #[{ claim with hasExact := isSolved && !forms.isEmpty }] ++ forms
    match ← attempt (reader.overItems? type) with
    | some form => return #[{ claim with hasExact := true }, { claim with type := form }] ++ forms
    | none => return #[claim] ++ forms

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
    let values := vars.filter (!conditions.contains ·)
    for value in values do
      let type ← inferType value
      if type.hasFVar then
        return .error s!"the type of the variable `{← value.fvarId!.getUserName}` is {← clipped type}, which depends on another variable. A number with a condition works, such as `place < items.length`"
    -- The values that each condition is about.
    let mut subjects : Array (Expr × Array Nat) := #[]
    for condition in conditions do
      let type ← inferType condition
      let own := values.zipIdx.filterMap fun (value, place) => if type.containsFVar value.fvarId! then some place else none
      let others := subjects.flatMap fun (other, places) => if type.containsFVar other.fvarId! then places else #[]
      subjects := subjects.push (condition, own ++ others.filter (!own.contains ·))
    -- First those about one value, because the others then do not hide that they fail.
    let (first, rest) := subjects.partition (·.2.size ≤ 1)
    for (condition, places) in (first ++ rest).reverse do
      let type ← inferType condition
      let some (prop, instance') ← reader.decide? type
        | return .error s!"Lean has no way to decide the condition {← clipped type}"
      let no := .lam `_ (mkNot prop) (mkRawNatLit (if let #[place] := places then 3 + place else 0)) .default
      code := mkApp5 (mkConst ``dite [one]) nat prop instance' (← mkLambdaFVars #[condition] code) no
    let inner := code
    code ← mkLambdaFVars values code
    let used := code.getUsedConstants
    let (models, rest) := used.partition reader.model.definitions.contains
    let (hidden, others) ← reader.follow rest
    let (calls, _) ← reader.callsIn ((← vars.mapM (inferType ·)).push conclusion)
    let (callsOfCode, areAll) ← reader.callsIn #[inner]
    let env ← getEnv
    let types ← values.mapM (inferType ·)
    return .ok {
      calls := values.zipIdx.filterMap fun (value, place) => if calls.contains value then some place else none
      hasAllCalls := claim.isSolved && areAll && callsOfCode.all calls.contains
      claim, models, hidden, leftOut?
      reliesOnProof := ← (others.push code).anyM reader.reliesOnProof
      types, areFinite := types.map fun type => (type.constName?.bind (enum? env)).isSome
      code := (← overModels models code) }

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

/-- Other values of the type of `value`: for a field, those that a wrong model could give. -/
private partial def Reader.others (reader : Reader) (value : Expr) (numbers : Array Int) (texts : Array String)
    (depth : Nat := 5) : MetaM (Option Expr) := do
  let type ← whnfR (← inferType value)
  let some name := type.getAppFn.constName? | return none
  if depth == 0 then return none
  let list (values : List Expr) := do return some (← mkListLit type values)
  let mapped (items : Expr) (change : Expr → MetaM Expr) : MetaM Expr := do
    let some item := (← whnfR (← inferType items)).getAppArgs[0]? | throwError "not a list"
    withLocalDeclD `item item fun item => do mkAppM ``List.map #[← mkLambdaFVars #[item] (← change item), items]
  let ofItems (items : Expr) (change : Expr → MetaM Expr) : MetaM Expr := do
    let some item := (← whnfR (← inferType items)).getAppArgs[0]? | throwError "not a list"
    withLocalDeclD `item item fun item => do
      let some more ← reader.others item numbers texts (depth - 1) | mkListLit type []
      mkAppM ``List.flatMap #[← mkLambdaFVars #[item] (← mapped more change), items]
  let fixed ← constants type numbers texts
  if name == ``Nat then
    return ← list (fixed ++ [mkNatAdd value (mkNatLit 1), mkNatSub value (mkNatLit 1), mkNatAdd value (mkNatLit 1000003)])
  if name == ``Int then
    let number (value : Int) := toExpr value
    return ← list [number 0, ← mkAppM ``HAdd.hAdd #[value, number 1], ← mkAppM ``HSub.hSub #[value, number 1],
      ← mkAppM ``HAdd.hAdd #[value, number 1000003], ← mkAppM ``HSub.hSub #[value, number 1000003]]
  unless fixed.isEmpty do return ← list fixed
  if name == ``Option then
    let some item := type.getAppArgs[0]? | return none
    let none' ← mkListLit type [mkApp (mkConst ``Option.none type.getAppFn.constLevels!) item]
    let some' ← mkListLit type (← (← constants item numbers texts).mapM fun item => mkAppM ``Option.some #[item])
    let changed ← ofItems (← mkAppM ``Option.toList #[value]) fun item => mkAppM ``Option.some #[item]
    return some (← mkAppM ``List.append #[← mkAppM ``List.append #[none', some'], changed])
  if name == ``List then
    let rest ← mkAppM ``List.tail #[value]
    let first ← mkAppM ``List.take #[mkNatLit 1, value]
    let changed ← ofItems first fun item => mkAppM ``List.cons #[item, rest]
    let empty ← mkListLit type.getAppArgs[0]! []
    return some (← mkAppM ``List.append #[← mkListLit type [empty, rest, ← mkAppM ``List.append #[value, first]], changed])
  if name == ``Array then
    let some more ← reader.others (← mkAppM ``Array.toList #[value]) numbers texts (depth - 1) | return none
    return some (← mapped more fun items => mkAppM ``List.toArray #[items])
  unless isStructure (← getEnv) name && (reader.isProject name || name == ``Prod) do return none
  let mut found ← mkListLit type []
  for field in getStructureFields (← getEnv) name do
    let some more ← reader.others (← mkProjection value field) numbers texts (depth - 1) | continue
    let some changed ← attempt <| mapped more (withField value field) | continue
    found ← mkAppM ``List.append #[found, changed]
  return some found
where
  attempt (action : MetaM Expr) : MetaM (Option Expr) := try some <$> action catch _ => return none
  /-- `{ value with field := new }`. -/
  withField (value : Expr) (field : Name) (new : Expr) : MetaM Expr := do
    let type ← whnfR (← inferType value)
    let env ← getEnv
    let ctor := getStructureCtor env type.getAppFn.constName!
    let fields ← (getStructureFields env ctor.induct).mapM fun other =>
      if other == field then return new else mkProjection value other
    let made := mkAppN (mkConst ctor.name type.getAppFn.constLevels!) (type.getAppArgs ++ fields)
    Meta.check made
    return made

/-- For each field of the result, a function from a result to those that differ from it in this field only.
It also takes the results for other inputs, for more values of the field. -/
private def Reader.changes (reader : Reader) (numbers : Array Int) (texts : Array String) :
    MetaM (Array (Name × Expr)) := do
  let env ← getEnv
  let fields := match reader.output.getAppFn.constName? with
    | some name => if isStructure env name then getStructureFields env name else #[]
    | none => #[]
  let results ← mkAppM ``List #[reader.output]
  withLocalDeclD `value reader.output fun value => withLocalDeclD `more results fun more => do
    if fields.isEmpty then
      let own ← reader.others value numbers texts
      let all ← match own with
        | some own => mkAppM ``List.append #[own, more]
        | none => pure more
      return #[(.anonymous, ← mkLambdaFVars #[value, more] all)]
    fields.filterMapM fun field => try
        let change ← withLocalDeclD `new (← inferType (← mkProjection value field)) fun new => do
          mkLambdaFVars #[new] (← Reader.others.withField value field new)
        let given ← withLocalDeclD `other reader.output fun other => do mkLambdaFVars #[other] (← mkProjection other field)
        let mut news ← mkAppM ``List.map #[given, more]
        if let some own ← reader.others (← mkProjection value field) numbers texts then
          news ← mkAppM ``List.append #[own, news]
        return some (field, ← mkLambdaFVars #[value, more] (← mkAppM ``List.map #[change, news]))
      catch _ => return none

/-! ## Running the statements -/

/-- How many values to try for a variable, combinations for one input, and combinations in all. -/
private def maxValues : Nat := 40
private def maxCombinations : Nat := 24
private def maxTried : Nat := 1200
/-- How many inputs to take, half of them the shortest, and to make from the one that shows a fault. -/
private def maxInputs : Nat := 400
/-- One of so many of these inputs is tried for each fault, and all only for one that would give a warning.
Most of the time goes to faults that stay open, for which nearly nothing else is found with the others. -/
private def everyFew : Nat := 4
private def maxNear : Nat := 40
/-- To how many inputs the statements may lead from the one that shows a fault. -/
private def maxAsked : Nat := 8
/-- How many calls of `evaluate` are written down for a statement. -/
private def maxRecorded : Nat := 1000
/-- How many other answers to try for a field, and how many evaluations for that in all, to see which
theorems say something about the field. -/
private def maxAnswers : Nat := 60
private def maxNaming : Nat := 3000
private def maxSomeResults : Nat := 12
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

/-- Values for the variables of a statement, from one input, its result, and other inputs. With `at?`, the
variable in that place is always the input itself. -/
private unsafe def Runner.combinations (runner : Runner) (call : Value × Value) (others : Array Value)
    (at? : Option Nat := none) : Array (Array Value) := Id.run do
  let several := (runner.pools.filter (·.isNone)).size > 1
  let choices : Array (Array Value) := (runner.pools.zip runner.check.types).mapIdx fun place => fun
    | (some pool, type) =>
      let values : List Value := unsafeCast (apply pool #[call.1, call.2])
      let small (value : Value) : Bool := (unsafeCast value : Nat) < 100
      let values := if runner.onlySmall && type.isConstOf ``Nat then values.filter small else values
      (values.take maxValues).toArray
    | (none, _) => if several && at? != some place then #[call.1] ++ others else #[call.1]
  let total := choices.foldl (· * ·.size) 1
  let mut found := #[]
  if at?.isNone && choices.size > 1 then
    -- The fields of the input in their order, as a definition with several arguments often gets them.
    let types := runner.check.types
    let inOrder := choices.zipIdx.filterMap fun (values, place) => values[(types.extract 0 place).count types[place]!]?
    if inOrder.size == choices.size then found := found.push inOrder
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
  /-- The inputs that the statements are tried with, and the answers of the unchanged model. -/
  calls : Array (Value × Value)
  /-- Whether two inputs are the same, when Lean can decide that. -/
  areSame? : Option Value
  /-- The statements that left a fault open, although Lean can evaluate them. -/
  untold : IO.Ref (Array Unread)
  /-- With everything that was compiled for the statements. -/
  env : Environment
  reader : Reader
  /-- The constants of the model. -/
  numbers : Array Int
  texts : Array String
  /-- Some results of the unchanged model. -/
  results : List Value

@[noinline] private unsafe def valueOf (env : Environment) (name : Name) : BaseIO (Except String Value) :=
  return env.evalConst Value {} name

/-- The compiled copies of `names`. A definition without arguments is computed here. `none` when that
takes too many steps. -/
private unsafe def compiledCopies (env : Environment) (tag : String) (names : Array Name) (ticks : Ticks) :
    IO (Option (Std.HashMap Name Value)) := do
  let mut found := {}
  for name in names do
    let some (.ok value) ← evaluated ticks (valueOf env (copyName tag name)) | return none
    found := found.insert name value
  return some found

/-- `evaluate`, but it also adds the input of each call to `asked`. -/
@[noinline, never_extract] private unsafe def recorded (asked : IO.Ref (Array Value)) (evaluate input : Value) : Value :=
  unsafeBaseIO do
    asked.modify fun known => if known.size < maxRecorded then known.push input else known
    return apply evaluate #[input]

/-- The statement about a model, and about the unchanged one where `changed` has no other. -/
@[noinline] private unsafe def Runner.about (runner : Runner) (base changed : Std.HashMap Name Value) : BaseIO Value :=
  return apply runner.run <| runner.check.models.map fun name => (changed[name]? <|> base[name]?).getD none

/-- Whether a statement holds for some values, as in `Check.code`. `none` when that takes too many
steps. -/
private unsafe def verdict? (ticks : Ticks) (statement : Value) (args : Array Value) : IO (Option Nat) :=
  return (← evaluated ticks (applied statement args)).map (unsafeCast ·)

/-- The values of a statement for the call in the place `index`, with a few of the inputs next to it. -/
private unsafe def Runner.forCall (runner : Runner) (calls : Array (Value × Value)) (index : Nat) : Array (Array Value) :=
  runner.combinations calls[index]! ((calls.extract (index - 4) (index + 5)).map (·.1))

/-- Tries a statement with the unchanged model, for which it is proven, and keeps the values. Leaves out
those for which it takes too many steps. Takes a few of the inputs, or all when none of the few meets the
conditions. -/
private unsafe def Runner.prepare (runner : Runner) (base : Std.HashMap Name Value)
    (calls : Array (Value × Value)) (ticks : Ticks) : IO (Except String Runner) := do
  let tooLong := "its evaluation takes too many steps"
  let some statement ← evaluated ticks (runner.about base {}) | return .error tooLong
  let try' (onlySmall : Bool) : IO (Option (Except String Runner)) := do
    let runner := { runner with base := statement, onlySmall }
    let mut tried := #[]
    let mut isMet := false
    let mut unfinished := 0
    let (few, others) := (Array.range calls.size).partition (· % everyFew == 0)
    for (index, count) in (few ++ others).zipIdx do
      if tried.size ≥ maxTried || (runner.pools.isEmpty && count > 0) then break
      if count ≥ few.size && isMet then break
      for args in runner.forCall calls index do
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
  /-- The inputs with which the last statements called `evaluate`. -/
  asked : IO.Ref (Array Value)
  /-- The statements that were evaluated, but not for all values that matter. -/
  untold : IO.Ref (Array Unread)

/-- As `verdict?`, for a statement about a changed model. Values that are too much for the unchanged
model say nothing about the fault. -/
private unsafe def Trial.verdict (trial : Trial) (runner : Runner) (statement : Value) (args : Array Value) :
    IO (Option Nat) := do
  if let some found ← verdict? trial.ticks statement args then return found
  if (← verdict? trial.ticks runner.base args).isSome then trial.unfinished.modify (· + 1)
  return none

private unsafe def Trial.isOver (trial : Trial) : IO Bool := return (← trial.unfinished.get) ≥ maxUnfinished

/-- What a statement says about one input. -/
private inductive Says where
  | no
  /-- It holds, and was evaluated for all values of its other variables. -/
  | yes
  /-- Its conditions exclude the input. -/
  | nothing
  /-- It was not evaluated for this input, or not for all values of its other variables. -/
  | unknown (reason : String)

private def tooMany : String := "it has too many values for a variable to try them all"

/-- Whether a combination has all values of each variable, other than of the one at `place?`. -/
private unsafe def Runner.areAll (runner : Runner) (tried : Array (Array Value)) (place? : Option Nat := none) : Bool :=
  tried.size < maxCombinations
    && (runner.check.areFinite.zip (runner.pools.map (·.isSome))).zipIdx.all fun ((isFinite, hasPool), place) =>
      (isFinite && hasPool) || some place == place?

/-- What a statement says about the input of `call`. `trial.asked` then has the inputs of all its calls. -/
private unsafe def Trial.about (trial : Trial) (runner : Runner) (statement : Value) (call : Value × Value) :
    IO Says := do
  let mut said := if runner.check.hasAllCalls then Says.nothing
    else .unknown "it can call `evaluate` for the same input in more ways than Lean can find"
  for place in runner.check.calls do
    let tried := runner.combinations call #[] (some place)
    let mut found := #[]
    for args in tried do
      match ← trial.verdict runner statement args with
      | none => return .unknown "its evaluation takes too many steps"
      | some 2 => return .no
      | some result => found := found.push result
      if ← trial.isOver then return .unknown "its evaluation takes too many steps"
    -- A condition that is only about the input excludes it for all values of the others.
    if found.contains (3 + place) then continue
    if !runner.areAll tried (some place) then said := .unknown tooMany
    else if found.contains 1 && said matches .nothing then said := .yes
  return said

private unsafe def Trial.fails (trial : Trial) (runner : Runner) (statement : Value) (tried : Array (Array Value)) :
    IO Bool := do
  for args in tried do
    -- Where the statement is false for the proven model too, its evaluation is wrong.
    if (← trial.verdict runner statement args) == some 2 then return (← verdict? trial.ticks runner.base args) != some 2
    if ← trial.isOver then return false
  return false

/-- Whether two inputs are the same. `none` when Lean cannot decide that. -/
private unsafe def Rules.isSame? (rules : Rules) (a b : Value) : Option Bool :=
  if ptrAddrUnsafe a == ptrAddrUnsafe b then some true
  else (rules.areSame?).map fun same => (unsafeCast (apply same #[a, b]) : Bool)

/-- What the statements say about the answers of the changed model for the input of `call`.

Only `accepted` warns the user, so this is the principle: a fault is accepted when it is certain that nobody
can prove its answer wrong from the public theorems. For that, each theorem that the fault can reach must be
evaluated for the changed model, for this input, and completely:

* for each call of `evaluate` in it, with the values of its variables for which that call gets this input,
* with all values of the other variables,
* and when it also calls `evaluate` for other inputs, all of this has to be certain for those too. The
  answer for this input can be wrong because of a theorem that gives the answer for another one.

A model that answers these inputs as the changed one does, and all others as the proven one, then satisfies
every theorem. In all other cases the fault stays open, unless some values contradict it. That includes a
theorem about another definition that the fault changes: the theorem has then another meaning for the changed
model, and other theorems, also private ones, can say what that definition does. -/
private unsafe def Rules.accepts (rules : Rules) (affected : Array Name) (statements : Array (Runner × Value))
    (call : Value × Value) (trial : Trial) : IO Judgement := do
  let evaluate := rules.scored.scoring.prepared.model.evaluate
  let untold (runner : Runner) (reason : String) : IO Unit := do
    let { name, line, .. } := runner.check.claim
    trial.untold.modify (·.push { name, line, about := #[], reason })
  let mut isCertain := true
  let mut applying := #[]
  let mut calls := #[call]
  let mut next := 0
  while next < calls.size do
    let call := calls[next]!
    next := next + 1
    for (runner, statement) in statements do
      let { claim, models, types, .. } := runner.check
      if !models.contains evaluate || claim.hasExact then
        let tried := runner.combinations call #[]
        if ← trial.fails runner statement tried then return .contradicted
        unless claim.hasExact || runner.areAll tried do
          isCertain := false
          untold runner tooMany
        continue
      trial.asked.set #[]
      let said ← if !types.isEmpty then trial.about runner statement call else
        match ← trial.verdict runner statement #[] with
        | some 2 => pure .no
        | some _ => pure .nothing
        | none => pure (.unknown "its evaluation takes too many steps")
      let said := if models.any fun name => name != evaluate && affected.contains name then
          match said with
          | .no => .no
          | _ => .unknown "it is also about another definition that the fault changes"
        else said
      let asked ← trial.asked.get
      match said with
      | .no => return .contradicted
      | .unknown reason =>
        isCertain := false
        untold runner reason
      | .yes => if next == 1 then applying := applying.push runner
      | .nothing => pure ()
      -- A statement without variables is about this input only when it calls `evaluate` for it.
      if types.isEmpty then
        if asked.size < 2 || asked.all fun input => rules.isSame? input call.1 == some false then continue
      for input in asked do
        let known := calls.map fun (known, _) => rules.isSame? known input
        if known.contains (some true) then continue
        if known.contains none || calls.size ≥ maxAsked || asked.size ≥ maxRecorded then
          isCertain := false
          untold runner "it also calls `evaluate` for other inputs, and not all of them were examined"
          break
        let some model := rules.base[evaluate]? | return .open
        match ← evaluated trial.ticks (applied model #[input]) with
        | some result => calls := calls.push (input, result)
        | none =>
          isCertain := false
          untold runner "it also calls `evaluate` for an input that takes too many steps"
    if ← trial.isOver then return .open
  return if isCertain then .accepted applying else .open

/-- `keepsProofs` is false for a changed model that was compiled without its proofs. -/
private unsafe def Rules.judge (rules : Rules) (site : Name) (keepsProofs : Bool) (changed : Std.HashMap Name Value)
    (call : Value × Value) (near : IO (Array (Value × Value))) (ticks : Ticks) : IO Judgement := do
  let { model, .. } := rules.scored.scoring.prepared
  let affected := model.pathTo site
  let unread := rules.unread.filter (·.about.any affected.contains)
  let isUsable (check : Check) := !check.hidden.any affected.contains && (keepsProofs || !check.reliesOnProof)
  let concerned := rules.runners.filter fun { check, .. } => (check.models ++ check.hidden).any affected.contains
  let relevant := concerned.filter (isUsable ·.check)
  let isOpen := !unread.isEmpty || relevant.size < concerned.size
  let trial : Trial := { ticks, unfinished := ← IO.mkRef 0, asked := ← IO.mkRef #[], untold := ← IO.mkRef #[] }
  let changed := match changed[model.evaluate]? with
    | some evaluate => changed.insert model.evaluate (unsafeCast (recorded trial.asked evaluate))
    | none => changed
  let mut statements := #[]
  for runner in relevant do
    match ← evaluated ticks (runner.about rules.base changed) with
    | some statement => statements := statements.push (runner, statement)
    | none => trial.unfinished.modify (· + 1)
  let judgement ← rules.accepts affected statements call trial
  if judgement matches .contradicted then return .contradicted
  if unread.any (·.isLate) then return .late
  if isOpen || (← trial.isOver) then return .open
  for (runner, statement) in statements do
    if ← trial.fails runner statement runner.tried then return .contradicted
    if ← trial.isOver then return .open
  if judgement matches .accepted _ then
    for (runner, statement) in statements do
      unless runner.pools.isEmpty do
        let mut count := runner.tried.size
        for index in [0:rules.calls.size] do
          if index % everyFew == 0 then continue
          if count ≥ maxTried then break
          let values := runner.forCall rules.calls index
          count := count + values.size
          if ← trial.fails runner statement values then return .contradicted
          if ← trial.isOver then return .open
  let mut near ← near
  unless judgement matches .accepted _ do
    near := near.zipIdx.filterMap fun (call, index) => if index % everyFew == 0 then some call else none
  let inputs := #[call.1] ++ near.map (·.1)
  for (runner, statement) in statements do
    unless runner.pools.isEmpty do
      for call in near.push call do
        if ← trial.fails runner statement (runner.combinations call inputs) then return .contradicted
        if ← trial.isOver then return .open
  -- A model that does not answer is not one that the rules accept.
  if (← trial.unfinished.get) > 0 then return .open
  for unread in ← trial.untold.get do
    rules.untold.modify fun known => if known.any (·.line == unread.line) then known else known.push unread
  return judgement

/-- `evaluate`, but with another answer for one input. -/
@[noinline, never_extract] private unsafe def answering (rules : Rules) (input answer evaluate asked : Value) : Value :=
  if rules.isSame? input asked != some false then answer else apply evaluate #[asked]

/-- The theorems among `applying` that say something about the answer for this input, each with the fields
that it is about. A theorem is about a field when some other value of it, with all else as in the answers
of the model and of the fault, makes the theorem false. So a theorem such as
`input.total ≤ 5000 ∨ (evaluate input).review = true` says nothing about a total of 5000. -/
private unsafe def Rules.named (rules : Rules) (applying : Array Runner) (changed : Std.HashMap Name Value)
    (call : Value × Value) (actual : Value) (changes : Array (Name × Value)) (ticks : Ticks) :
    IO (Array (Claim × Array Name)) := do
  let evaluate := rules.scored.scoring.prepared.model.evaluate
  let some proven := rules.base[evaluate]? | return #[]
  let mut found := #[]
  let mut left := maxNaming
  for runner in applying do
    if runner.check.claim.name.isAnonymous then continue
    let mut about := #[]
    for (field, change) in changes do
      let mut isAbout := false
      for start in [call.2, actual] do
        let some answers ← evaluated ticks (applied change #[start, unsafeCast rules.results]) | continue
        for answer in (unsafeCast answers : List Value).take maxAnswers do
          if isAbout || left == 0 then break
          let model := (changed[evaluate]?).getD proven
          let answered : Value := unsafeCast (answering rules call.1 answer model)
          let some statement ← evaluated ticks (runner.about rules.base (changed.insert evaluate answered)) | continue
          for place in runner.check.calls do
            for args in runner.combinations (call.1, answer) #[] (some place) do
              if isAbout || left == 0 then break
              left := left - 1
              isAbout := (← verdict? ticks statement args) == some 2
      if isAbout then about := about.push field
    unless about.isEmpty do found := found.push (runner.check.claim, about)
  return found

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
  let base ← match ← clock.run (compiledCopies prepared.env "base" model.definitions) with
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
  let mut env ← withEquality prepared.env
  let mut areSame? := none
  let equality ← inEnvironment env <| withLocalDeclD `a input fun a => withLocalDeclD `b input fun b => do
    mkLambdaFVars #[a, b] (← mkDecide (← mkEq a b))
  if let .ok (code, _) := equality then
    if let .ok (same, after) ← compiled env `Strength.areSame code then
      env := after
      areSame? := some same
  let mut rules : Rules := {
    scored, runners := #[], unread := #[], base, clock, calls, areSame?, untold := ← IO.mkRef #[]
    env, reader, numbers, texts, results := (calls.extract 0 maxSomeResults).toList.map (·.2) }
  let mut pools : Array (Expr × Except String Value) := #[]
  let mut claims := #[]
  for claim in ← readClaims (prepared.source.setMainModule spec.module) spec.module spec.source do
    if let .ok claim := claim then
      let forms := match ← inEnvironment env (reader.forms claim) with
        | .ok (forms, _) => forms
        | .error _ => #[{ claim with isSolved := false }]
      claims := claims ++ forms.map .ok
    else claims := claims.push claim
  let mut count := 0
  for claim in claims do
    if (← IO.monoMsNow) > clock.stop then return .error "its statements take too long to evaluate"
    if (← clock.stopped.get) ≥ maxStopped then return .error "its statements take too many steps"
    count := count + 1
    let claim ← match claim with
      | .ok claim => pure claim
      | .error unread =>
        rules := { rules with unread := rules.unread.push { unread with about := model.definitions } }
        continue
    let named := match ← inEnvironment env (reader.reached claim.type.getUsedConstants) with
      | .ok (about, _) => about
      | .error _ => model.definitions
    if named.isEmpty then continue
    let skip (reason : String) (rules : Rules) (isLate := false) : Rules := if claim.hasExact then rules else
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
    match ← compiled env (.num `Strength.statement count) checked.code with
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
        else if !runner.isMet && !checked.models.contains model.evaluate then rules := skip "no tried input meets its conditions" rules
  return .ok { rules with env }

private def Unread.json (unread : Unread) : Json := Json.mkObj <|
  [("line", toJson unread.line), ("reason", .str unread.reason)]
    ++ (if unread.name.isAnonymous then [] else [("theorem", jsonName unread.name)])

/-- The compiled functions of `Reader.changes`, which only a spec with an accepted fault needs. -/
private unsafe def Rules.changes (rules : Rules) (known : IO.Ref (Option (Array (Name × Value)))) :
    IO (Array (Name × Value)) := do
  if let some known ← known.get then return known
  let mut found := #[]
  if let .ok (codes, _) := ← inEnvironment rules.env (rules.reader.changes rules.numbers rules.texts) then
    let mut env := rules.env
    for ((field, code), index) in codes.zipIdx do
      if let .ok (change, after) ← compiled env (.num `Strength.change index) code then
        env := after
        found := found.push (field, change)
  known.set (some found)
  return found

/-- Judges one fault, and prints it when the statements accept it. The action then finds the theorems about it.
That tries answers that no fault gives, which can end the process, so the judgement goes first. -/
private unsafe def Rules.judgeFault (rules : Rules) (fault : Shown)
    (changes : IO.Ref (Option (Array (Name × Value)))) : IO (Judgement × Option (IO Unit)) := do
  let { scoring, faults, .. } := rules.scored
  let { prepared, spec, model, .. } := scoring
  let some (site, _, term) := faults[fault.index]? | return (.open, none)
  let tag := s!"fault{fault.index}"
  let env ← match fault.env? with
    | some env => pure env
    | none => match ← prepared.compile tag site term with
      | .done _ env => pure env
      | _ => return (.open, none)
  let some (decoder, _) := model.parts? | return (.open, none)
  let names := prepared.names (some site)
  let keepsProofs := names.all fun name => (env.find? (copyName tag name)).all fun info =>
    !((info.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``lcProof))
  -- A thread that was left behind can clear the flag that `hasFailed` reads.
  if !keepsProofs && (← rules.clock.isLate.get) then return (.late, none)
  let judged ← rules.clock.run fun ticks => do
    let some changed ← compiledCopies env tag names ticks | return none
    let some evaluate := changed[prepared.model.evaluate]? | return none
    let some probe ← probed ticks model fault.input | return none
    let some call := probe.call? | return none
    let some actual ← evaluated ticks (answer (decoder (unsafeCast evaluate)) fault.input) | return none
    return some (← rules.judge site keepsProofs changed call (rules.callsNear fault.input ticks) ticks, probe, actual, changed, call)
  let (judgement, probe, actual, changed, call) ← match judged with
    | .done (some judged) => pure judged
    | .late => return (.late, none)
    | _ => return (.open, none)
  let .accepted applying := judgement | return (judgement, none)
  print "gap" [("spec", spec.id), ("index", fault.index), ("input", fault.input), ("model", parsed probe.expected),
    ("fault", actual.json)]
  let find : IO Unit := do
    -- The keys of the answers are the names of the fields. Others do not count here.
    let isSame (field : Name) : Bool := match parsed probe.expected, actual.json with
      | .obj proven, .obj wrong => match proven.get? field.getString!, wrong.get? field.getString! with
        | some a, some b => a == b
        | _, _ => false
      | _, _ => false
    let changes := (← rules.changes changes).filter fun (field, _) => field.isAnonymous || !isSame field
    let named ← match ← rules.clock.run fun ticks => do
        let some evaluate := changed[prepared.model.evaluate]? | return #[]
        let some answer ← evaluated ticks (applied evaluate #[call.1]) | return #[]
        rules.named applying changed call answer changes ticks with
      | .done named => pure named
      | _ => pure #[]
    let mut lines : Array (Claim × Array Name) := #[]
    for (claim, fields) in named do
      match lines.findIdx? (·.1.line == claim.line) with
      | some known => lines := lines.modify known fun (claim, others) => (claim, others ++ fields.filter (!others.contains ·))
      | none => lines := lines.push (claim, fields)
    let applying := lines.map fun ({ name, line, .. }, fields) =>
      Json.mkObj [("theorem", jsonName name), ("line", toJson line),
        ("fields", toJson ((fields.filter (!·.isAnonymous)).map (·.toString (escape := false)))),
        ("whole", toJson (fields.contains .anonymous))]
    print "named" [("spec", spec.id), ("index", fault.index), ("applying", .arr applying)]
  return (judgement, some find)

/-- Checks the rules of one spec. Returns how many threads wait after their last step. -/
private unsafe def checkRules (scored : Scored) : IO Nat := do
  let id := scored.scoring.spec.id
  print "rules" [("spec", id)]
  let clock : Clock := { stop := (← IO.monoMsNow) + maxTotal, stopped := ← IO.mkRef 0, isLate := ← IO.mkRef false }
  match ← readRules scored clock with
  | .error reason => print "unruled" [("spec", id), ("reason", .str reason)]
  | .ok rules =>
    let changes ← IO.mkRef none
    for fault in scored.shown do
      if (← clock.stopped.get) ≥ maxStopped then break
      -- The caller leaves this fault out when it ends the process.
      print "checking" [("spec", id), ("index", fault.index)]
      let (judgement, find?) ← if (← IO.monoMsNow) > clock.stop then pure (.late, none) else rules.judgeFault fault changes
      print "judged" [("spec", id), ("index", fault.index), ("result", .str judgement.name)]
      if let some find := find? then
        if scored.scoring.spec.names then
          print "naming" [("spec", id), ("index", fault.index)]
          find
    let untold ← rules.untold.get
    print "ruled" [("spec", id), ("inputs", rules.calls.size), ("unread", .arr ((rules.unread ++ untold).map (·.json)))]
  if ← clock.isLate.get then
    -- The thread that still runs shares its flag with the score of the next spec.
    print "restart" [("spec", id)]
    IO.Process.exit 0
  clock.stopped.get

unsafe def run : List String → IO UInt32 := runWith checkRules

end Strength
