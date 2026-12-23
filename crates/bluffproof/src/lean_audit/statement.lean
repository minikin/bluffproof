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

/-- A term that reads the variables of the statement `type` from the array `values`, returns `skip`
when a condition does not hold, and otherwise what `leaf` makes of the conclusion. Also returns the
types of the variables. -/
partial def reader (values result skip : Expr) (type : Expr) (leaf : Array Expr → Expr → EvalM Expr) :
    EvalM (Expr × Array Expr) := do
  let rec go (type : Expr) (vars types : Array Expr) : EvalM (Expr × Array Expr) := do
    let type := type.consumeMData
    let .forallE name domain body _ := type | return (← leaf vars type, types)
    let name := name.eraseMacroScopes
    if ← isProp domain then
      let some inst ← decidable? domain
        | refuse s!"Lean has no way to decide the condition `{← ppExpr domain}`"
      let (yes, types) ← withLocalDeclD name domain fun condition => do
        let (body, types) ← go (body.instantiate1 condition) vars types
        return (← mkLambdaFVars #[condition] body, types)
      let no := .lam `_ (mkNot domain) (ok result skip) .default
      return (mkApp5 (mkConst ``dite [.succ .zero]) (outcome result) domain inst yes no, types)
    -- A bounded quantifier in the conclusion, as in `∀ x ∈ list, ...`, is decided as a whole.
    if !vars.isEmpty && (← isProp type) && (← decidable? type).isSome then
      return (← leaf vars type, types)
    let decoder? ← try
        if (← getEnv).contains ``FromJson && (← getLevel domain) == .succ .zero then
          synthInstance? (mkApp (mkConst ``FromJson [.zero]) domain)
        else pure none
      catch _ => pure none
    if !(← getEnv).contains ``FromJson then
      refuse "the file imports nothing that reads JSON, such as `Specs.OracleWire`"
    let some decoder := decoder?
      | refuse s!"it cannot make values of the type `{← ppExpr domain}` of `{name}`"
    withLocalDeclD name domain fun var => do
      let (body, types) ← go (body.instantiate1 var) (vars.push var) (types.push domain)
      let value := mkApp4 (mkConst ``Array.getD [.zero]) (mkConst ``Json) values
        (mkRawNatLit vars.size) (mkConst ``Json.null)
      let read := mkApp3 (mkConst ``fromJson? [.zero]) domain decoder value
      return (mkApp5 (mkConst ``Except.bind [.zero, .zero, .zero]) (mkConst ``String) domain result read
        (← mkLambdaFVars #[var] body), types)
  go type #[] #[]

/-- What an input does to a statement. -/
inductive Verdict where
  | unreadable | excluded | holds | fails
  deriving BEq

/-- Whether a statement holds for given values, and the types of its variables. -/
unsafe def compile (type : Expr) : EvalM ((Array Json → Verdict) × Array Expr) := do
  let nat := mkConst ``Nat
  let (code, types) ← withLocalDeclD `values jsonArray fun values => do
    let (body, types) ← reader values nat (mkRawNatLit 0) type fun _ conclusion => do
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
unsafe def explain (type : Expr) (values : Array Json) : EvalM (Option Failing × List String) := do
  let row := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Bool)
    (mkApp (mkConst ``List [.zero]) (mkConst ``String))
  let rows := mkApp (mkConst ``List [.zero]) row
  let texts ← IO.mkRef #[]
  let strings (terms : List Expr) : MetaM Expr := mkListLit (mkConst ``String) terms
  let code ← withLocalDeclD `values jsonArray fun array => do
    let skip := mkApp (mkConst ``List.nil [.zero]) row
    let (body, _) ← reader array rows skip type fun vars conclusion => do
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

/-- Smaller values to try in place of `json`, the smallest first. -/
partial def smaller (json : Json) : Array Json :=
  match json with
  | .num number => Id.run do
    if number.exponent != 0 || number.mantissa == 0 then return #[]
    let mut found := if number.mantissa < 0 then #[.num (.fromInt (-number.mantissa))] else #[]
    let mut gap := number.mantissa.natAbs
    while gap > 0 do
      let size : Int := number.mantissa.natAbs - gap
      found := found.push (.num (.fromInt (if number.mantissa < 0 then -size else size)))
      gap := gap / 2
    return found
  | .bool true => #[.bool false]
  | .str text =>
    if text.isEmpty then #[] else #[.str "", .str (text.take (text.length / 2)).toString, .str (text.dropEnd 1).toString]
  | .arr items =>
    let removed := (Array.range items.size).map fun index => .arr (items.eraseIdx! index)
    let changed := (Array.range items.size).flatMap fun index =>
      (smaller items[index]!).map fun item => .arr (items.set! index item)
    (if items.size > 2 then #[.arr #[], .arr (items.extract 0 (items.size / 2))] else #[]) ++ removed ++ changed
  | .obj fields =>
    fields.toList.toArray.flatMap fun (key, value) =>
      let null := if value.isNull then #[] else #[Json.null]
      (null ++ smaller value).map (json.setObjVal! key ·)
  | _ => #[]

end Statement
