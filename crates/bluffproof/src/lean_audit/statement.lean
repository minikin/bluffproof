/-! Evaluates the statement of a theorem for given values, without a proof. The caller has loaded
the project's modules and refused every command that could run code. What this finds shows that a
statement is false. That it finds nothing shows nothing. -/

namespace Statement

open Lean Meta

/-- A failure says what stands in the way of an evaluation, for the user. -/
abbrev EvalM := ExceptT String MetaM

private def refuse (reason : String) : EvalM α := ExceptT.mk (pure (.error reason))

private def jsonArray : Expr := mkApp (mkConst ``Array [.zero]) (mkConst ``Json)

private def outcome (result : Expr) : Expr :=
  mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) result

private def ok (result value : Expr) : Expr :=
  mkApp3 (mkConst ``Except.ok [.zero, .zero]) (mkConst ``String) result value

private def decidable? (prop : Expr) : MetaM (Option Expr) := do
  try synthInstance? (mkApp (mkConst ``Decidable) prop) catch _ => return none

/-! A machine has states that no JSON holds. The value of a variable for one is a list of commands,
and stands for the state after them. `machine?` is the module of such a model. -/

/-- The type of the JSON values for a variable of type `type`. -/
def valueType (machine? : Option Name) (type : Expr) : Expr :=
  match machine? with
  | some module =>
    if type.consumeMData.isConstOf (module ++ `State) then
      mkApp (mkConst ``List [.zero]) (mkConst (module ++ `Command))
    else type
  | none => type

/-- The setup that a condition `Reachable setup state` in `body` gives the variable `state`, or
otherwise the first one among the earlier variables. -/
private def setupOf (module : Name) (vars : Array Expr) (state body : Expr) : EvalM (Array Expr) := do
  let given ← forallTelescope body fun later _ => do
    for var in later do
      let type := (← inferType var).consumeMData
      if type.isAppOf (module ++ `Reachable) && type.appArg! == state then
        let setup := type.getAppArgs.pop
        if setup.all fun arg => later.all fun var => !arg.containsFVar var.fvarId! then
          return some setup
    return none
  if let some setup := given then return setup
  unless (← getEnv).contains (module ++ `Setup) do return #[]
  let some setup ← vars.findM? fun var => return (← inferType var).consumeMData.isConstOf (module ++ `Setup)
    | refuse "a state needs the setup of its commands"
  return #[setup]

/-- A function from a list of commands to the state after them. -/
private def runner (module : Name) (setup : Array Expr) (commands state : Expr) : MetaM Expr := do
  let next ← withLocalDeclD `state state fun before =>
    withLocalDeclD `command (mkConst (module ++ `Command)) fun command => do
      let after ← mkAppM ``Prod.fst #[mkAppN (mkConst (module ++ `step)) (setup ++ #[before, command])]
      mkLambdaFVars #[before, command] after
  withLocalDeclD `commands commands fun list => do
    let after ← mkAppM ``List.foldl #[next, mkAppN (mkConst (module ++ `init)) setup, list]
    mkLambdaFVars #[list] after

/-- A term that reads the variables of the statement `type` from the array `values`, returns `skip`
when a condition does not hold, and otherwise what `leaf` makes of the conclusion. Also returns the
types of the variables. -/
partial def reader (machine? : Option Name) (values result skip : Expr) (type : Expr)
    (leaf : Array Expr → Expr → EvalM Expr) : EvalM (Expr × Array Expr) := do
  -- `reached` holds the variables for states, each with the setup of its commands.
  let rec go (type : Expr) (vars types : Array Expr) (reached : Array (Expr × Array Expr)) :
      EvalM (Expr × Array Expr) := do
    let type := type.consumeMData
    let .forallE name domain body _ := type | return (← leaf vars type, types)
    let name := name.eraseMacroScopes
    if ← isProp domain then
      if let some module := machine? then
        let condition := domain.consumeMData
        if condition.isAppOf (module ++ `Reachable) && !body.hasLooseBVar 0
            && reached.contains (condition.appArg!, condition.getAppArgs.pop) then
          -- It holds for each state that commands make.
          return ← go (body.lowerLooseBVars 1 1) vars types reached
      let some inst ← decidable? domain
        | refuse s!"Lean has no way to decide the condition `{← ppExpr domain}`"
      let (yes, types) ← withLocalDeclD name domain fun condition => do
        let (body, types) ← go (body.instantiate1 condition) vars types reached
        return (← mkLambdaFVars #[condition] body, types)
      let no := .lam `_ (mkNot domain) (ok result skip) .default
      return (mkApp5 (mkConst ``dite [.succ .zero]) (outcome result) domain inst yes no, types)
    -- A bounded quantifier in the conclusion, as in `∀ x ∈ list, ...`, is decided as a whole.
    if !vars.isEmpty && (← isProp type) && (← decidable? type).isSome then
      return (← leaf vars type, types)
    let source := valueType machine? domain
    let decoder? ← try
        if (← getEnv).contains ``FromJson && (← getLevel domain) == .succ .zero then
          synthInstance? (mkApp (mkConst ``FromJson [.zero]) source)
        else pure none
      catch _ => pure none
    if !(← getEnv).contains ``FromJson then
      refuse "the file imports nothing that reads JSON, such as `Specs.OracleWire`"
    let some decoder := decoder?
      | refuse s!"it cannot make values of the type `{← ppExpr domain}` of `{name}`"
    withLocalDeclD name domain fun var => do
      let next := body.instantiate1 var
      let run? ← match machine? with
        | some module =>
          if source == domain then pure none
          else pure (some (module, ← setupOf module vars var next))
        | none => pure none
      let reached := match run? with
        | some (_, setup) => reached.push (var, setup)
        | none => reached
      let (body, types) ← go next (vars.push var) (types.push domain) reached
      let value := mkApp4 (mkConst ``Array.getD [.zero]) (mkConst ``Json) values
        (mkRawNatLit vars.size) (mkConst ``Json.null)
      let read := mkApp3 (mkConst ``fromJson? [.zero]) source decoder value
      let read ← match run? with
        | some (module, setup) =>
          pure (mkApp5 (mkConst ``Except.map [.zero, .zero, .zero]) (mkConst ``String) source domain
            (← runner module setup source domain) read)
        | none => pure read
      return (mkApp5 (mkConst ``Except.bind [.zero, .zero, .zero]) (mkConst ``String) domain result read
        (← mkLambdaFVars #[var] body), types)
  go type #[] #[] #[]

/-- What an input does to a statement. -/
inductive Verdict where
  | unreadable | excluded | holds | fails
  deriving BEq

/-- Whether a statement holds for given values, and the types of its variables. -/
unsafe def compile (machine? : Option Name) (type : Expr) : EvalM ((Array Json → Verdict) × Array Expr) := do
  let nat := mkConst ``Nat
  let (code, types) ← withLocalDeclD `values jsonArray fun values => do
    let (body, types) ← reader machine? values nat (mkRawNatLit 0) type fun _ conclusion => do
      let some inst ← decidable? conclusion
        | refuse s!"Lean has no way to decide `{← ppExpr conclusion}`"
      return ok nat (mkApp5 (mkConst ``ite [.succ .zero]) nat conclusion inst
        (mkRawNatLit 1) (mkRawNatLit 2))
    return (← mkLambdaFVars #[values] body, types)
  if types.isEmpty then refuse "it has no variable"
  let run ← evalExpr (Array Json → Except String Nat) (← mkArrow jsonArray (outcome nat)) code
    (checkMeta := false)
  return (fun values => match run values with
    | .error _ => .unreadable
    | .ok 0 => .excluded
    | .ok 1 => .holds
    | .ok _ => .fails, types)

/-- Whether JSON is a value for a variable of type `type`. -/
unsafe def decodes (machine? : Option Name) (type : Expr) : MetaM (Json → Bool) := do
  let source := valueType machine? type
  let json := mkConst ``Json
  let code ← withLocalDeclD `json json fun value => do
    let read ← mkAppOptM ``fromJson? #[source, none, value]
    mkLambdaFVars #[value] (← mkAppM ``Except.toBool #[read])
  evalExpr (Json → Bool) (← mkArrow json (mkConst ``Bool)) code (checkMeta := false)

/-- The parts of `a ∧ b ∧ c`. -/
partial def conjuncts (prop : Expr) : List Expr :=
  match prop.consumeMData.and? with
  | some (left, right) => conjuncts left ++ conjuncts right
  | none => [prop]

/-- Both sides of an equation, a comparison or an equivalence. -/
private def sides? (prop : Expr) : Option (Expr × Expr) :=
  let prop := prop.consumeMData
  if [``Eq, ``Iff, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Ne].any prop.isAppOf && prop.getAppNumArgs ≥ 2
  then some (prop.appFn!.appArg!, prop.appArg!) else none

private def boolTerm (value : Bool) : Expr := mkConst (if value then ``true else ``false)

/-- A term for how Lean prints `value`, or for the empty text. -/
private def printed (value : Expr) : MetaM Expr := do
  let empty := mkStrLit ""
  try
    if ← isProp value then
      let some inst ← decidable? value | return empty
      return mkApp5 (mkConst ``ite [.succ .zero]) (mkConst ``String) value inst (mkStrLit "true") (mkStrLit "false")
    let some inst ← synthInstance? (← mkAppM ``Repr #[← inferType value]) | return empty
    mkAppOptM ``reprStr #[none, inst, value]
  catch _ => return empty

/-- The first part of the conclusion that is wrong, and what its two sides are. -/
structure Failing where
  text : String
  left : String
  right : String

/-- Explains why the statement fails for `values`. Also returns the values as Lean writes them. -/
unsafe def explain (machine? : Option Name) (type : Expr) (values : Array Json) : EvalM (Option Failing × List String) := do
  let row := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Bool)
    (mkApp (mkConst ``List [.zero]) (mkConst ``String))
  let rows := mkApp (mkConst ``List [.zero]) row
  let texts ← IO.mkRef #[]
  let strings (terms : List Expr) : MetaM Expr := mkListLit (mkConst ``String) terms
  let code ← withLocalDeclD `values jsonArray fun array => do
    let skip := mkApp (mkConst ``List.nil [.zero]) row
    let (body, _) ← reader machine? array rows skip type fun vars conclusion => do
      let mut terms := [mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Bool)
        (mkApp (mkConst ``List [.zero]) (mkConst ``String)) (boolTerm true)
        (← strings (← vars.toList.mapM (printed ·)))]
      for part in conjuncts conclusion do
        let some inst ← decidable? part | refuse "no parts"
        texts.modify (·.push (toString (← ppExpr part)))
        let both ← match sides? part with
          | some (left, right) => strings [← printed left, ← printed right]
          | none => strings []
        terms := terms ++ [mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Bool)
          (mkApp (mkConst ``List [.zero]) (mkConst ``String))
          (mkApp2 (mkConst ``Decidable.decide) part inst) both]
      return ok rows (← mkListLit row terms)
    mkLambdaFVars #[array] body
  let run ← evalExpr (Array Json → Except String (List (Bool × List String)))
    (← mkArrow jsonArray (outcome rows)) code (checkMeta := false)
  let .ok ((_, written) :: parts) := run values | return (none, [])
  let texts ← texts.get
  let failing? := parts.zipIdx.find? (!·.1.1)
  return (failing?.map fun ((_, both), index) =>
    { text := texts[index]?.getD "", left := both[0]?.getD "", right := both[1]?.getD "" }, written)

/-- What `evaluate` gives, as JSON, for an input in JSON. -/
unsafe def model? (module : Name) : MetaM (Option (Json → Except String Json)) := do
  let env ← getEnv
  let evaluate := module ++ `evaluate
  let input := module ++ `SpecInput
  let output := module ++ `SpecOutput
  unless [evaluate, input, output, ``FromJson, ``ToJson].all env.contains do return none
  try
    let json := mkConst ``Json
    let code ← withLocalDeclD `json json fun value => do
      let read ← mkAppOptM ``fromJson? #[mkConst input, none, value]
      let write ← withLocalDeclD `input (mkConst input) fun var => do
        mkLambdaFVars #[var] (← mkAppM ``toJson #[mkApp (mkConst evaluate) var])
      let result := mkApp5 (mkConst ``Except.map [.zero, .zero, .zero]) (mkConst ``String)
        (mkConst input) json write read
      mkLambdaFVars #[value] result
    return some (← evalExpr (Json → Except String Json) (← mkArrow json (outcome json)) code
      (checkMeta := false))
  catch _ => return none

private def distinctSmaller (orig : Json) (candidates : Array Json) : Array Json :=
  (candidates.foldl (init := (({orig.compress} : Std.HashSet String), #[])) fun (seen, found) item =>
    let key := item.compress
    if seen.contains key then (seen, found) else (seen.insert key, found.push item)).2

/-- Smaller values to try in place of `json`, the smallest first. -/
partial def smaller (json : Json) : Array Json :=
  match json with
  | .num number => Id.run do
    if number.exponent != 0 || number.mantissa == 0 then return #[]
    let mut found : Array Json := #[.num (.fromInt 0), .num (.fromInt 1)]
    if number.mantissa < 0 then
      found := found.push (.num (.fromInt (-1)))
      found := found.push (.num (.fromInt (-number.mantissa)))
    let mag := number.mantissa.natAbs
    let signed (n : Nat) : Json := .num (.fromInt (if number.mantissa < 0 then -(n : Int) else (n : Int)))
    let mut half := mag / 2
    while half > 0 do
      found := found.push (signed half)
      half := half / 2
    let mut gap := mag / 2
    while gap > 0 do
      found := found.push (signed (mag - gap))
      gap := gap / 2
    return distinctSmaller json found
  | .bool true => #[.bool false]
  | .str text =>
    if text.isEmpty then #[] else
      let chars := (text.toList.eraseDups.take 8).toArray.map fun c => .str (String.singleton c)
      let half := text.length / 2
      let slices := #[
        .str "",
      ] ++ chars ++ #[
        .str (text.take half).toString,
        .str (text.drop half).toString,
        .str (text.dropEnd 1).toString,
        .str (text.drop 1).toString
      ]
      distinctSmaller json slices
  | .arr items =>
    if items.isEmpty then #[] else
      let singletons := if items.size > 1 then items.map fun item => .arr #[item] else #[]
      let halves := if items.size > 2 then
        #[.arr (items.extract 0 (items.size / 2)), .arr (items.extract (items.size / 2) items.size)]
      else #[]
      let removed := (Array.range items.size).map fun index => .arr (items.eraseIdx! index)
      let changed := (Array.range items.size).flatMap fun index =>
        (smaller items[index]!).map fun item => .arr (items.set! index item)
      distinctSmaller json (#[.arr #[]] ++ singletons ++ halves ++ removed ++ changed)
  | .obj fields =>
    let pairs := fields.toList
    let dropped := pairs.toArray.flatMap fun (key, value) =>
      let erased := #[Json.mkObj (pairs.filter (·.1 != key))]
      let nulled := if value.isNull then #[] else #[json.setObjVal! key Json.null]
      erased ++ nulled
    let changed := pairs.toArray.flatMap fun (key, value) =>
      (smaller value).map (json.setObjVal! key ·)
    distinctSmaller json (dropped ++ changed)
  | _ => #[]

end Statement
