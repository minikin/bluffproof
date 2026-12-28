/-! The faults of the strength score. A fault is one change in the elaborated body of `evaluate`, or
of a project definition that it reaches. This part lists the changes. It need not find out whether
the changed term has the right type: the kernel does that when the program adds the definition. -/

open Lean Meta

namespace Strength

/-! ## The faults -/

inductive Kind where
  | replaced | alwaysTrue | alwaysFalse | noUpdate
  /-- A case of a `match` gives the result of another one. -/
  | wrongCase (number count : Nat)
  /-- No fault, but the unchanged model that calls `fail` where a condition holds, or does not. -/
  | seen (holds : Bool)
  /-- The same for a case of a `match`. -/
  | seenCase (number count : Nat)
  /-- No fault, but a call of a function of Lean. It tells which calls no fault says anything about. -/
  | called

/-- A changed term. The types around it can hold copies of it, which then have to change as well. -/
structure Swap where
  old : Expr
  new : Expr
  /-- The two terms of `Fault.alone?` in the place of `old`. -/
  alone? : Option (Expr × Expr) := none
  /-- Whether `old` is a condition, so that Lean has to decide `new` in another way. -/
  isCondition : Bool := false
  /-- How many copies the last term had in which this did not fit. -/
  tried : Nat := 0
  deriving Inhabited

/-- An expression of the model that faults change: `term`, or its argument at `position`. The place
tells two equal arguments apart, such as two literals. -/
structure Part where
  term : Expr
  position? : Option Nat := none
  deriving BEq, Hashable, Inhabited

/-- One change, and what a reader needs to see of it. -/
structure Fault where
  kind : Kind := .replaced
  before : Expr
  after : Expr
  /-- The term around a changed literal, which means little by itself. -/
  around? : Option (Expr × Expr) := none
  /-- Whether `around?` may still be set: no binder lies between the change and the current term. -/
  isBare : Bool := false
  /-- What the `match` of a `wrongCase` looks at, or the field of a `noUpdate`. -/
  subject? : Option Expr := none
  field : String := ""
  lctx : LocalContext := {}
  insts : LocalInstances := #[]
  /-- The smallest condition around the change. -/
  part? : Option Expr := none
  /-- Two bodies for the search of the limit of that condition: with it alone, and with true, in
  the place of the whole condition. They differ where it does not hold. -/
  alone? : Option (Expr × Expr) := none
  /-- Whether the change fits the types around it. If not, the term next to the fault is unchanged. -/
  fits : Bool := true
  /-- What to change in all places at once if the change of one place does not fit. -/
  swaps : Array Swap := #[]
  /-- The expressions around the change, from the inside to the outside. -/
  parts : Array Part := #[]
  /-- The smallest condition around the change, or the argument in it that a function of the project
  gets. A condition is one part, but a test of that function says nothing about its argument. -/
  own? : Option Part := none
  /-- The smallest argument of a function of the project around the change. -/
  argument? : Option Part := none
  /-- Whether the change is in an implicit argument, which can repeat what another one says. -/
  isImplicit : Bool := false
  /-- Whether a mark is at a fixed limit. See `isLimit`. -/
  isLimit : Bool := false
  deriving Inhabited

/-- The part of the model that the fault changes. -/
def Fault.own (fault : Fault) : Part := (fault.own? <|> fault.parts[0]?).getD { term := fault.before }

/-- Whether the change only shows that the model gets to a place. See `Kind.seen`. -/
def Fault.isMark (fault : Fault) : Bool := fault.kind matches .seen _ | .seenCase ..

/-- Whether this is a change that an implementation could make by mistake. -/
def Fault.isChange (fault : Fault) : Bool := !fault.isMark && !(fault.kind matches .called)

def failName : Name := `Strength.fail

/-- `term : type`, which raises a flag when it runs. -/
def raising (type term : Expr) : Expr := mkApp2 (mkConst failName) type term

/-- Stands for a proof. The compiled model has no proofs, so a change may leave one without a
reason, and the model still runs. -/
def proofOf (proposition : Expr) : Expr := mkApp (mkConst ``lcProof) proposition

/-- Each fault with the whole changed term. -/
abbrev Faults := Array (Fault × Expr)

/-- Puts the changed terms back into the term around them. `wrapAlone` does so for the search. -/
private def rebuild (faults : Faults) (wrap : Expr → MetaM Expr) (leavesTerm := false)
    (wrapAlone : Expr → MetaM Expr := wrap) : MetaM Faults :=
  faults.mapM fun (fault, term) => do
    let alone? ← fault.alone?.mapM fun (alone, always) => return (← wrapAlone alone, ← wrapAlone always)
    return ({ fault with alone?, isBare := fault.isBare && !leavesTerm }, ← wrap term)

/-- Notes that `parts` are around the changes. -/
private def inParts (faults : Faults) (parts : Array Part) : Faults :=
  faults.map fun (fault, term) => ({ fault with parts := fault.parts ++ parts }, term)

/-- Shows a changed literal together with the call that it is an argument of. -/
private def widen (faults : Faults) (whole : Expr) : Faults :=
  faults.map fun (fault, term) =>
    if fault.isBare then ({ fault with around? := some (whole, term), isBare := false }, term) else (fault, term)

/-- Builds a term that decides `condition`, if there is a way to decide it. -/
private def withDecision? (condition : Expr) (build : Expr → Expr → MetaM Expr) : MetaM (Option Expr) := do
  try return some (← build condition (← synthInstance (mkApp (mkConst ``Decidable) condition)))
  catch _ => return none

/-- A fault that does not fit the terms around it. `term` stays as it is, and the report names the
fault. Every change that cannot be made takes this way, so that none is lost. -/
private def leftOut (fault : Fault) (term : Expr) : Fault × Expr :=
  ({ fault with fits := false, alone? := none }, term)

def sourceName (name : Name) : Name := (Compiler.isUnsafeRecName? name).getD name

/-- Whether the definition belongs to Lean. -/
def isOfToolchain (env : Environment) (name : Name) : Bool :=
  (env.getModuleIdxFor? name).any fun index =>
    [`Init, `Std, `Lean].contains env.header.moduleNames[index.toNat]!.getRoot

/-- Whether `proposition` holds, or `none` when a computation does not tell. -/
def holdsByComputation? (proposition : Expr) : MetaM (Option Bool) := do
  try
    let value ← whnfD (← mkDecide proposition)
    return if value.isConstOf ``true then some true else if value.isConstOf ``false then some false else none
  catch _ => return none

/-- Some value of `type`, as simple as possible, or one of `params`. The code of Lean can work with
it: a value whose proofs would be wrong could make it read outside of an array. Its numbers are 0, or 1
where 0 does not do, as for the step of a range. -/
partial def anyValue? (type : Expr) (params : Array Expr) (depth : Nat := 6) : MetaM (Option Expr) := do
  let type ← whnf type
  if depth == 0 || type.isSort then return none
  if ← isProp type then return some (proofOf type)
  if type.isForall then
    return ← forallBoundedTelescope type (some 1) fun inner result => do
      (← anyValue? result (params ++ inner) (depth - 1)).mapM (mkLambdaFVars inner ·)
  for param in params do
    if ← isDefEq (← inferType param) type then return some param
  let .const name levels := type.getAppFn | return none
  if let (``Decidable, #[condition]) := type.getAppFnArgs then
    return some (← mkAppOptM ``Decidable.isFalse #[condition, proofOf (mkNot condition)])
  let ofLean := isOfToolchain (← getEnv) name
  if ofLean then
    if let some instance' ← synthInstance? (← mkAppM ``Inhabited #[type]) then
      return some (← mkAppOptM ``default #[type, instance'])
  let some (.inductInfo info) := (← getEnv).find? name | return none
  for (ctor, number) in info.ctors.flatMap fun ctor => if ofLean then [(ctor, 0), (ctor, 1)] else [(ctor, 0)] do
    let mut value := mkAppN (mkConst ctor levels) (type.getAppArgs.extract 0 info.numParams)
    let mut rest ← whnf (← inferType value)
    let mut complete := true
    while complete do
      let .forallE _ domain result _ := rest | break
      let field? ← if ← isProp domain then do
          let holds? ← holdsByComputation? domain
          pure <| if holds? == some true || (holds?.isNone && !ofLean) then some (proofOf domain) else none
        -- 0 is in most limits, and a number of the model need not be.
        else if ofLean && domain.isConstOf ``Nat then pure (some (mkNatLit number))
        else anyValue? domain params (depth - 1)
      match field? with
      | some field =>
        value := mkApp value field
        rest ← whnf (result.instantiate1 field)
      | none => complete := false
    if complete then
      if ← isDefEq rest type then return some value
  return none

/-- The changes in the definition of a proposition of the project, such as `Good n`. They stand in
the place of the call, because Lean has to find a new way to decide the changed one. -/
private def definitionFaults (condition : Expr) (change : Expr → MetaM Faults) : MetaM Faults := do
  let env ← getEnv
  let some name := condition.getAppFn.constName? | return #[]
  if isOfToolchain env name || isMatcherCore env name then return #[]
  let some value ← delta? condition.getAppFn | return #[]
  let args := condition.getAppArgs
  lambdaBoundedTelescope value args.size fun params body => do
    if params.size != args.size then return ← change (value.beta args)
    let called (term : Expr) := term.replaceFVars params args
    return (← change body).map fun (fault, changed) =>
      ({ fault with before := called fault.before, after := called fault.after, part? := fault.part?.map called
                    around? := fault.around?.map fun (a, b) => (called a, called b) }, called changed)

/-! ## Proofs in a changed term -/

/-- `body` with `lcProof` in the place of each proof. -/
def eraseProofs (body : Expr) : MetaM Expr :=
  Meta.transform body (pre := erase)
where
  erase (term : Expr) : MetaM TransformStep := do
    if ← isProof term then return .done term
    match term with
    | .letE name type _ body nondep =>
      if ← isProp type then return .continue (some (.letE name type (proofOf type) body nondep))
      return .continue
    | .app .. =>
      let function := term.getAppFn
      let mut args := term.getAppArgs
      let mut type ← inferType function
      for position in [0:args.size] do
        type ← whnf type
        let .forallE _ domain result _ := type | break
        let domain := domain.headBeta
        if ← isProp domain then args := args.set! position (proofOf domain)
        type := result.instantiate1 args[position]!
      return .continue (some (mkAppN function args))
    | _ => return .continue

/-- `arg` with the propositions that a function of the type `type` gets proofs of. -/
private partial def fitArg (arg type : Expr) : MetaM Expr := do
  let .lam name domain body binder := arg | return arg
  let .forallE _ wanted result _ ← whnf type | return arg
  let wanted := wanted.headBeta
  let isOther ← isProp wanted <&&> isProp domain <&&> do return !(← isDefEq domain wanted)
  withLocalDecl name binder (if isOther then wanted else domain) fun param => do
    mkLambdaFVars #[param] (← fitArg (body.instantiate1 param) (result.instantiate1 param))

/-- The application after a change of one argument. The cases of `match h : n with` get a proof
about `n`, which now says something else. -/
private def fitProofs (function : Expr) (args : Array Expr) : MetaM Expr := do
  try
    let mut fitted := args
    let mut type ← inferType function
    for position in [0:args.size] do
      let .forallE _ domain result _ ← whnf type | break
      fitted := fitted.set! position (← fitArg args[position]! domain)
      type := result.instantiate1 fitted[position]!
    return mkAppN function fitted
  catch _ => return mkAppN function args

/-- Whether `changed` has the type `type`, apart from its proofs. Lean can take very long to see that two
numbers differ, so an answer that takes too many steps is a no. -/
def fits (changed type : Expr) : MetaM Bool :=
  let limited := withTheReader Core.Context ({ · with maxHeartbeats := 2000 * 1000 })
  tryCatchRuntimeEx
    (withCurrHeartbeats <| limited do
      let changed ← eraseProofs changed
      isTypeCorrect changed <&&> do isDefEq (← inferType changed) type)
    fun _ => return false

/-- How many copies of `old` are in `term`. -/
partial def copies (old term : Expr) : Nat := (count term).run' {}
where
  count (term : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
    if term == old then return 1
    if let some known := (← get)[term]? then return known
    let found ← match term with
      | .app function arg => return (← count function) + (← count arg)
      | .lam _ type body _ | .forallE _ type body _ => return (← count type) + (← count body)
      | .letE _ type value body _ => return (← count type) + (← count value) + (← count body)
      | .mdata _ body | .proj _ _ body => count body
      | _ => pure 0
    modify (·.insert term found)
    return found

/-- `term` with `new` for all copies of `old`. -/
private def Swap.apply (swap : Swap) (new term : Expr) : MetaM Expr := do
  if !swap.isCondition then return term.replace fun part => if part == swap.old then some new else none
  let decision ← synthInstance (mkApp (mkConst ``Decidable) new)
  Meta.transform term (pre := fun part => do
    if part == swap.old then return .done new
    unless part.getAppFn.isConst do return .continue
    let (``Decidable, #[condition]) := (← inferType part).getAppFnArgs | return .continue
    if ← withReducible (isDefEq condition swap.old) then return .done decision
    return .continue)

/-- `term` without the functions that Lean made for a `match` and whose types hold `old`. -/
private def withoutMatchers (old term : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform term (pre := fun part => do
    let some name := part.getAppFn.constName? | return .continue
    unless isMatcherCore env name do return .continue
    let some value ← delta? part.getAppFn | return .continue
    let whole := value.beta part.getAppArgs
    return if copies old whole > 0 then .visit whole else .continue)

/-- Tries the changes that do not fit again, now with all copies in `term`. The caller goes from the
inside to the outside, so the changed part stays as small as possible. -/
private def withCopies (faults : Faults) (term : Expr) : MetaM Faults :=
  faults.mapM fun (fault, same) => do
    if fault.fits || fault.swaps.isEmpty then return (fault, same)
    let mut swaps := #[]
    for swap in fault.swaps do
      let count := copies swap.old term
      if count > swap.tried then
        for simplify in [pure, withoutMatchers swap.old] do
          let changed? ← try
              let term ← simplify term
              let changed ← swap.apply swap.new term
              if ← fits changed (← inferType term) then
                let alone? ← swap.alone?.mapM fun (alone, always) =>
                  return (← swap.apply alone term, ← swap.apply always term)
                pure (some (alone?, changed))
              else pure none
            catch _ => pure none
          if let some (alone?, changed) := changed? then
            return ({ fault with fits := true, alone?, isBare := false }, changed)
      swaps := swaps.push { swap with tried := max count swap.tried }
    return ({ fault with swaps }, same)

private def isNumber (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  return type.isConstOf ``Nat || type.isConstOf ``Int

/-- The changes of the operators in a condition, each with the changed condition. -/
private partial def conditionFaults (condition : Expr) : MetaM Faults := do
  let condition := condition.consumeMData
  let function := condition.getAppFn
  let args := condition.getAppArgs
  let lctx ← getLCtx
  let insts ← getLocalInstances
  let one (changed : Expr) : Fault × Expr :=
    ({ before := condition, after := changed, part? := some condition, lctx, insts }, changed)
  -- A type can have `≤` without a `<`. Then `a ≤ b ∧ ¬b ≤ a` says the same.
  let compared (operator : Name) (α a b : Expr) : MetaM Faults := do
    let other? ← try
        let other ← mkAppOptM operator #[α, none, a, b]
        pure <| if (← synthInstance? (mkApp (mkConst ``Decidable) other)).isSome then some other else none
      catch _ => pure none
    if let some other := other? then return #[one other]
    let back := mkNot (mkAppN function ((args.set! 2 b).set! 3 a))
    let isStrict := function.isConstOf ``LT.lt || function.isConstOf ``GT.gt
    return #[one (if isStrict then mkOr condition back else mkAnd condition back)]
  let connected (other : Name) (a b : Expr) := do
    let left := (← conditionFaults a).map fun (fault, a) => (fault, mkApp2 function a b)
    let right := (← conditionFaults b).map fun (fault, b) => (fault, mkApp2 function a b)
    return left ++ right |>.push (one (mkApp2 (mkConst other) a b))
  match condition.getAppFnArgs with
  | (``LE.le, #[α, _, a, b]) => compared ``LT.lt α a b
  | (``LT.lt, #[α, _, a, b]) => compared ``LE.le α a b
  | (``GE.ge, #[α, _, a, b]) => compared ``GT.gt α a b
  | (``GT.gt, #[α, _, a, b]) => compared ``GE.ge α a b
  -- `(b : Bool) = true` is how Lean reads a `Bool` as a condition. The walk changes the `Bool`.
  | (``Eq, #[_, _, b]) =>
    return if b.isConstOf ``Bool.true then #[] else #[one (mkAppN (mkConst ``Ne function.constLevels!) args)]
  | (``Ne, #[_, _, _]) => return #[one (mkAppN (mkConst ``Eq function.constLevels!) args)]
  | (``And, #[a, b]) => connected ``Or a b
  | (``Or, #[a, b]) => connected ``And a b
  | (``Not, #[a]) => return (← conditionFaults a).map fun (fault, a) => (fault, mkNot a)
  | _ =>
    return (← insideParts condition conditionFaults) ++ (← definitionFaults condition conditionFaults)
where
  /-- The changes in the propositions that `∀`, `∃` or the cases of a `match` put together. -/
  insideParts (condition : Expr) (change : Expr → MetaM Faults) : MetaM Faults := do
    if condition.isForall then return ← underForall condition change
    let args := condition.getAppArgs
    let mut found := #[]
    for position in [0:args.size] do
      found := found ++ (← rebuild (← underLambda args[position]! change) fun arg =>
        return mkAppN condition.getAppFn (args.set! position arg))
    return found
  underForall (condition : Expr) (change : Expr → MetaM Faults) : MetaM Faults := do
    let .forallE name domain body binder := condition | return #[]
    let inDomain ← if ← isProp domain then change domain else pure #[]
    let inBody ← withLocalDecl name binder domain fun param => do
      rebuild (← change (body.instantiate1 param)) (mkForallFVars #[param] ·) (leavesTerm := true)
    return inDomain.map (fun (fault, domain) => (fault, .forallE name domain body binder)) ++ inBody.map general
  underLambda (arg : Expr) (change : Expr → MetaM Faults) : MetaM Faults := do
    let type ← inferType arg
    if type.isProp then return ← change arg
    unless type.isForall && (← forallTelescopeReducing type fun _ result => return result.isProp) do return #[]
    lambdaTelescope arg fun params body => do
      return (← rebuild (← change body) (mkLambdaFVars params ·) (leavesTerm := true)).map general
  /-- The search cannot look at a condition about a bound variable alone. -/
  general (one : Fault × Expr) : Fault × Expr := ({ one.1 with part? := none }, one.2)

/-- The condition whose limit the search looks for. Two numbers are equal at a single place, which
is easy to miss. It is where `≤` between them ends. -/
private def searched (condition : Expr) : MetaM Expr := do
  let compared (α a b : Expr) := do
    if ← isNumber α then mkAppOptM ``LE.le #[α, none, a, b] else return condition
  match condition.consumeMData.getAppFnArgs with
  | (``Ne, #[α, a, b]) => compared α a b
  | (``Eq, #[α, a, b]) =>
    if !b.isConstOf ``Bool.true then return ← compared α a b
    match a.getAppFnArgs with
    | (``BEq.beq, #[α, _, a, b]) | (``bne, #[α, _, a, b]) => compared α a b
    | _ => return condition
  | _ => return condition

/-- The type as an enum: at least two constructors, none with an argument. -/
private def enum? (env : Environment) (type : Name) : Option InductiveVal := do
  let .inductInfo info ← env.find? type | none
  guard (info.numParams == 0 && info.numIndices == 0 && info.ctors.length > 1)
  guard <| info.ctors.all fun ctor => match env.find? ctor with
    | some (.ctorInfo ctor) => ctor.numFields == 0
    | _ => false
  return info

/-- The other operator with the same arguments and type. -/
private def otherOperator? : Name → Option Name
  | ``HAdd.hAdd => some ``HSub.hSub
  | ``HSub.hSub => some ``HAdd.hAdd
  | ``HMul.hMul => some ``HAdd.hAdd
  | ``HDiv.hDiv => some ``HMul.hMul
  | ``HMod.hMod => some ``HDiv.hDiv
  | _ => none

/-- The other function of the same type. -/
private def otherFunction? : Name → Option Name
  | ``Bool.and => some ``Bool.or
  | ``Bool.or => some ``Bool.and
  | ``BEq.beq => some ``bne
  | ``bne => some ``BEq.beq
  | ``List.any => some ``List.all
  | ``List.all => some ``List.any
  | ``Nat.min => some ``Nat.max
  | ``Nat.max => some ``Nat.min
  | ``Nat.ble => some ``Nat.blt
  | ``Nat.blt => some ``Nat.ble
  | ``Ordering.isLE => some ``Ordering.isLT
  | ``Ordering.isLT => some ``Ordering.isLE
  | ``Ordering.isGE => some ``Ordering.isGT
  | ``Ordering.isGT => some ``Ordering.isGE
  | ``Ordering.isEq => some ``Ordering.isNe
  | ``Ordering.isNe => some ``Ordering.isEq
  | _ => none

/-- Whether `term` is a number that does not depend on the input, and more than a step away from 0. -/
private def isFixedNumber (term : Expr) : MetaM Bool := do
  let term ← zetaReduce term
  if term.hasFVar || term.hasLooseBVars || !(← isNumber (← inferType term)) then return false
  let term := if term.isAppOfArity ``Neg.neg 3 then term.appArg! else term
  let size? (term : Expr) : Option Nat := match term, term.getAppFnArgs with
    | .lit (.natVal n), _ | _, (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
    | _, _ => none
  if let some n := size? term then return n > 1
  -- A computation can take very long. A number that is not known counts as a limit.
  let limited := withTheReader Core.Context ({ · with maxHeartbeats := 200 * 1000 })
  let known? := size? (← tryCatchRuntimeEx (withCurrHeartbeats <| limited <| whnfD term) fun _ => return term)
  return known?.all (· > 1)

/-- Whether an input that makes `condition` say `holds` has to get to a fixed limit, as in `300 ≤ hits`.
Tests can miss such a limit because it takes too many steps to get there. For other conditions a
side that no input shows is mostly one that cannot happen. -/
private def isLimit (condition : Expr) (holds : Bool) : MetaM Bool := do
  let either (a b : Expr) := isFixedNumber a <||> isFixedNumber b
  match condition.consumeMData.getAppFnArgs with
  | (``LE.le, #[_, _, a, b]) | (``LT.lt, #[_, _, a, b]) | (``GE.ge, #[_, _, a, b]) | (``GT.gt, #[_, _, a, b]) => either a b
  | (``Ne, #[_, a, b]) => pure !holds <&&> either a b
  | (``Eq, #[_, a, b]) =>
    unless b.isConstOf ``Bool.true do return ← pure holds <&&> either a b
    match a.getAppFnArgs with
    | (``BEq.beq, #[_, _, a, b]) => pure holds <&&> either a b
    | (``bne, #[_, _, a, b]) => pure !holds <&&> either a b
    -- `isFull hits 300`
    | (_, args) => args.anyM isFixedNumber
  | _ => return false

/-- A condition with its decision, and whether it has to hold for a program to look at the next one. -/
private abbrev Guard := Expr × Expr × Bool

/-- `term`, which raises a flag where `condition` holds, and where it does not. Its value and its type stay
the same, so this fits everywhere. The program looks at `condition` only behind `guards`. -/
private def marksOf (term condition decision : Expr) (guards : Array Guard := #[]) : MetaM Faults := do
  let lctx ← getLCtx
  let insts ← getLocalInstances
  let type ← inferType term
  let level ← whnf (← inferType type)
  unless level == .sort .one do return #[]
  let choose (condition decision yes no : Expr) := mkAppN (mkConst ``ite [.one]) #[type, condition, decision, yes, no]
  #[true, false].mapM fun holds => do
    let raised := raising type term
    let marked := if holds then choose condition decision raised term else choose condition decision term raised
    let marked := guards.foldr (init := marked) fun (condition, decision, holds) marked =>
      if holds then choose condition decision marked term else choose condition decision term marked
    let isLimit ← isLimit condition holds
    return ({ kind := .seen holds, before := condition, after := condition, isLimit, lctx, insts }, marked)

/-- The conditions in `condition`, each with its decision and what stands before it. One side of `a ∨ b` can
be out of reach while the whole condition is not. -/
private partial def withSides (condition decision : Expr) (guards : Array Guard := #[]) :
    MetaM (Array (Expr × Expr × Array Guard)) := do
  let condition := condition.consumeMData
  let decision? (side : Expr) := synthInstance? (mkApp (mkConst ``Decidable) side)
  let both (a b : Expr) (holds : Bool) := do
    let some first ← decision? a | return #[]
    let left ← withSides a first guards
    let some second ← decision? b | return left
    return left ++ (← withSides b second (guards.push (a, first, holds)))
  let sides ← match condition.getAppFnArgs with
    | (``And, #[a, b]) => both a b true
    | (``Or, #[a, b]) => both a b false
    | (``Not, #[a]) => do
      let some decision ← decision? a | pure #[]
      withSides a decision guards
    | _ => pure #[]
  return #[(condition, decision, guards)] ++ sides

/-- `min a b` is a limit without a condition in the source. -/
private def limitMarks (term : Expr) : MetaM Faults := do
  try
    let args := term.getAppArgs
    let condition ← mkAppM ``LE.le #[args[args.size - 2]!, args[args.size - 1]!]
    marksOf term condition (← synthInstance (mkApp (mkConst ``Decidable) condition))
  catch _ => return #[]

/-- A `Bool` that a function of Lean computes, as `Nat.ble a b` does, is a condition, too. -/
private def boolMarks (term : Expr) : MetaM Faults := do
  let some name := term.getAppFn.constName? | return #[]
  let isJoin := [``Bool.and, ``Bool.or, ``Bool.not, ``Decidable.decide, ``cond].contains name
  let env ← getEnv
  if !isOfToolchain env name || isJoin || isMatcherCore env name || (env.find? name matches some (.ctorInfo _)) then
    return #[]
  unless (← whnfR (← inferType term)).isConstOf ``Bool do return #[]
  let condition ← mkEq term (mkConst ``Bool.true)
  marksOf term condition (← synthInstance (mkApp (mkConst ``Decidable) condition))

/-- The faults of a call that compares and says `.lt`, `.eq` or `.gt`: two equal values count as less, or
as greater. That is where `≤` and `<` differ. -/
private def orderFaults (term : Expr) : MetaM Faults := do
  let some name := term.getAppFn.constName? | return #[]
  let env ← getEnv
  if !isOfToolchain env name || isMatcherCore env name || (env.find? name matches some (.ctorInfo _)) then return #[]
  unless (← whnfR (← inferType term)).isConstOf ``Ordering do return #[]
  let lctx ← getLCtx
  let insts ← getLocalInstances
  let one (after : Expr) : Fault × Expr := ({ before := term, after, lctx, insts }, after)
  match term.getAppFnArgs with
  | (``ite, _) | (``dite, _) | (``cond, _) | (``id, _) => return #[]
  | (``Ordering.then, #[a, _]) | (``Ordering.swap, #[a]) => return #[one a]
  | _ => return #[``Ordering.lt, ``Ordering.gt].map fun other => one (mkApp2 (mkConst ``Ordering.then) term (mkConst other))

/-- Whether no program gets a call of `name` wrong by itself: it only builds, converts or passes on values,
or its cases and functions are looked at in other ways. -/
private def isPlumbing (env : Environment) (name : Name) : Bool :=
  let ofClass := (env.getProjectionFnInfo? name).any (·.fromClass)
  isInstanceCore env name || isMatcherCore env name || (env.isProjectionFn name && !ofClass) ||
    isCasesOnRecursor env name || isNoConfusion env name || !(env.find? name matches some (.defnInfo _) | some (.opaqueInfo _)) ||
    [``ite, ``dite, ``cond, ``Decidable.decide, ``id, ``Id.run, ``inferInstance, ``default, ``Inhabited.default,
      ``OfNat.ofNat, ``OfScientific.ofScientific, ``Char.ofNat, ``Nat.cast, ``NatCast.natCast, ``Int.cast, ``IntCast.intCast,
      ``Pure.pure, ``Bind.bind, ``Functor.map, ``Seq.seq, ``SeqLeft.seqLeft, ``SeqRight.seqRight, ``ForIn.forIn, ``ForIn'.forIn',
      ``List.toArray, ``Array.toList, ``Vector.toList, ``String.toList, ``String.ofList, ``Function.comp, ``cast, ``Eq.mpr, ``Eq.mp].contains name

/-- A call of a function of Lean that a program can get wrong, as it is. -/
private def callOf (term : Expr) : MetaM Faults := do
  let some name := term.getAppFn.constName? | return #[]
  let env ← getEnv
  if !isOfToolchain env name || isPlumbing env name then return #[]
  let type ← whnfR (← inferType term)
  if type.isForall || type.isSort || type.isAppOf ``Decidable then return #[]
  return #[({ kind := .called, before := term, after := term, lctx := ← getLCtx, insts := ← getLocalInstances }, term)]

/-- Collection-level mutations with exact Lean 4 signatures and typecheck validation. -/
private def collectionFaults (term : Expr) : MetaM Faults := do
  let lctx ← getLCtx
  let insts ← getLocalInstances
  let expected ← inferType term
  let add (after : Expr) : MetaM (Option (Fault × Expr)) := do
    try
      if ← fits after expected then
        return some ({ before := term, after, isBare := false, lctx, insts }, after)
      return none
    catch _ => return none
  let mut targets : Array Expr := #[]
  let levels := term.getAppFn.constLevels!
  match term.getAppFnArgs with
  | (``List.drop, #[α, n, xs]) =>
    targets := #[mkAppN (mkConst ``List.take levels) #[α, n, xs], xs,
      mkAppN (mkConst ``List.drop levels) #[α, mkNatAdd n (mkNatLit 1), xs]]
  | (``List.take, #[α, n, xs]) =>
    targets := #[mkAppN (mkConst ``List.drop levels) #[α, n, xs], xs, ← mkListLit α [],
      mkAppN (mkConst ``List.take levels) #[α, mkNatAdd n (mkNatLit 1), xs]]
  | (``List.filter, #[α, p, xs]) =>
    let negP ← withLocalDeclD `x α fun x => do
      mkLambdaFVars #[x] (mkApp (mkConst ``Bool.not) (mkApp p x))
    targets := #[xs, ← mkListLit α [], mkAppN (mkConst ``List.filter levels) #[α, negP, xs]]
  | (``List.foldr, #[α, β, f, init, xs]) =>
    let u := levels[0]!
    targets := #[init,
      mkAppN (mkConst ``List.foldr levels) #[α, β, f, init, mkApp2 (mkConst ``List.reverse [u]) α xs],
      mkAppN (mkConst ``List.foldr levels) #[α, β, f, init, mkApp2 (mkConst ``List.tail [u]) α xs]]
  | (``List.foldl, #[α, β, f, init, xs]) =>
    let v := levels[1]!
    targets := #[init,
      mkAppN (mkConst ``List.foldl levels) #[α, β, f, init, mkApp2 (mkConst ``List.reverse [v]) β xs],
      mkAppN (mkConst ``List.foldl levels) #[α, β, f, init, mkApp2 (mkConst ``List.tail [v]) β xs]]
  | (``List.map, #[α, β, f, xs]) =>
    let u := levels[0]!
    targets := #[← mkListLit β [],
      mkAppN (mkConst ``List.map levels) #[α, β, f, mkApp2 (mkConst ``List.tail [u]) α xs]]
    if ← isDefEq α β then targets := targets.push xs
  | (``List.reverse, #[_, xs]) => targets := #[xs]
  | (``List.append, #[α, xs, ys]) =>
    targets := #[xs, ys, mkAppN (mkConst ``List.append levels) #[α, ys, xs]]
  | (``HAppend.hAppend, #[α, β, γ, inst, xs, ys]) =>
    if let (``List, #[elemTy]) := (← whnfR α).getAppFnArgs then
      let listTy ← mkAppM ``List #[elemTy]
      if (← isDefEq α listTy) && (← isDefEq β listTy) && (← isDefEq γ listTy) then
        targets := #[xs, ys, mkAppN (mkConst ``HAppend.hAppend levels) #[α, β, γ, inst, ys, xs]]
  | (``List.length, #[_, _xs]) =>
    targets := #[mkNatLit 0, mkNatAdd term (mkNatLit 1), mkNatSub term (mkNatLit 1)]
  | (``List.tail, #[_, xs]) => targets := #[xs]
  | (``List.dropLast, #[_, xs]) => targets := #[xs]
  | (``List.erase, #[_, _, xs, _]) => targets := #[xs]
  | (``List.set, #[_, xs, _, _]) => targets := #[xs]
  | _ => pure ()
  targets.filterMapM add

/-- The changes at the root of `term` that need no look inside it. -/
private def rootFaults (term : Expr) : MetaM Faults := do
  let env ← getEnv
  let lctx ← getLCtx
  let insts ← getLocalInstances
  let one (after : Expr) (isBare := false) : Fault × Expr :=
    ({ before := term, after, isBare, lctx, insts }, after)
  let constant (name : Name) : Faults := Id.run do
    let some (.ctorInfo ctor) := env.find? name | return #[]
    let some info := enum? env ctor.induct | return #[]
    return #[one (mkConst info.ctors[(ctor.cidx + 1) % info.ctors.length]!) true]
  let attempt (after : MetaM Expr) (name : Expr) (isBare := false) : MetaM Faults := do
    try return #[one (← after) isBare] catch _ => return #[leftOut (one name).1 term]
  match term with
  | .const name _ => return constant name
  | .lit (.natVal n) =>
    return (if n > 0 then #[one (mkRawNatLit (n - 1)) true] else #[]).push (one (mkRawNatLit (n + 1)) true)
  | .lit (.strVal text) => return #[one (mkStrLit (text ++ "x")) true]
  | _ => pure ()
  match term.getAppFnArgs with
  | (``OfNat.ofNat, #[α, .lit (.natVal n), _]) =>
    let numeral (n : Nat) := attempt (mkNumeral α n) (mkRawNatLit n) (isBare := true)
    return (← if n > 0 then numeral (n - 1) else pure #[]) ++ (← numeral (n + 1))
  | (``Char.ofNat, #[.lit (.natVal n)]) =>
    return #[one (mkApp term.getAppFn (mkRawNatLit (n + 1))) true]
  | (``Option.some, #[α, _]) => return #[one (mkApp (mkConst ``Option.none term.getAppFn.constLevels!) α)]
  | (name, args) =>
    let swapped (other : Name) (types : Nat) :=
      let some' := Array.map some
      attempt (mkAppOptM other (some' (args.extract 0 types) ++ #[none] ++ some' (args.extract (types + 1))))
        (mkConst other (term.getAppFn.constLevels!))
    if name == ``Min.min && args.size ≥ 2 then return (← swapped ``Max.max 1) ++ (← limitMarks term)
    if name == ``Max.max && args.size ≥ 2 then return (← swapped ``Min.min 1) ++ (← limitMarks term)
    if let some other := otherOperator? name then
      if args.size ≥ 4 then return ← swapped other 3
    if let some other := otherFunction? name then
      return #[one (mkAppN (mkConst other term.getAppFn.constLevels!) args)]
    let collections ← collectionFaults term
    if !collections.isEmpty then return collections
    orderFaults term

/-- `{ s with f := v }` is a constructor whose other arguments are the fields of `s`. -/
private def updateFaults (term : Expr) : MetaM Faults := do
  let env ← getEnv
  let some name := term.getAppFn.constName? | return #[]
  let some (.ctorInfo ctor) := env.find? name | return #[]
  let args := term.getAppArgs
  unless isStructure env ctor.induct && ctor.numFields > 1 && args.size == ctor.numParams + ctor.numFields do
    return #[]
  let sources := (args.extract ctor.numParams args.size).mapIdx fun index value =>
    match value with
    | .proj _ field source => if index == field then some source else none
    | _ => do
      let info ← env.getProjectionFnInfo? (← value.getAppFn.constName?)
      guard (info.i == index && info.ctorName == name && value.getAppNumArgs == ctor.numParams + 1)
      return value.appArg!
  let some source := sources.findSome? id | return #[]
  unless sources.all (fun other => other.isNone || other == some source) do return #[]
  let fields := getStructureFields env ctor.induct
  let mut found := #[]
  for index in [0:sources.size] do
    if sources[index]!.isNone then
      let changed := mkAppN term.getAppFn (args.set! (ctor.numParams + index) (.proj ctor.induct index source))
      let lctx ← getLCtx
      let insts ← getLocalInstances
      let field := toString fields[index]!
      found := found.push ({ kind := .noUpdate, field, before := term, after := changed, lctx, insts }, changed)
  return found

/-- `result` with some value for each of `params`, which only another case has. -/
private def withAnyValues? (params : Array Expr) (result : Expr) : MetaM (Option Expr) := do
  let mut values := #[]
  for param in params do
    let type := (← inferType param).replaceFVars (params.extract 0 values.size) values
    let some value ← try anyValue? type #[] catch _ => pure none | return none
    values := values.push value
  return some (result.replaceFVars params values)

private partial def transformSiteCalls (site : Name)
    (onSite : (Expr → MetaM Expr) → Expr → MetaM (Option Expr)) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun sub => do
    let some fn := sub.getAppFn.constName? | return .continue
    if sourceName fn != site then return .continue
    if let some rep ← onSite (transformSiteCalls site onSite) sub then
      return .done rep
    return .continue)

/-- Performs a 1-step unfold of self-recursive calls to `site` (including `_unsafe_rec`)
whose type matches `before`, instantiating `siteParams` (and matcher `params` when possible)
from the recursive call's arguments. Returns `(unfolded, hadSelfCall, hasIrreducible)`. -/
private def unfoldSelfCalls (site : Name) (siteParams : Array Expr) (term : Expr) (info : MatcherInfo)
    (index : Nat) (params others : Array Expr) (before changed : Expr) : MetaM (Expr × Bool × Bool) := do
  let beforeType ← inferType before
  let usesAltParams := before.hasAnyFVar fun id => params.any (·.fvarId! == id)
  let args := term.getAppArgs
  let first := info.getFirstAltPos
  let discrs := args.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs)
  let instantiateBefore (callArgs : Array Expr) : MetaM Expr := do
    if callArgs.size != siteParams.size then return before
    let before' := before.replaceFVars siteParams callArgs
    if !usesAltParams then return before'
    try
      let optType ← mkAppM ``Option #[beforeType]
      let noneExpr ← mkAppOptM ``Option.none #[some beforeType]
      let constMotive ← lambdaTelescope args[0]! fun mParams _ => mkLambdaFVars mParams optType
      let discrs' := discrs.map (·.replaceFVars siteParams callArgs)
      let mut newArgs := args.set! 0 constMotive
      for i in [0:info.numDiscrs] do
        newArgs := newArgs.set! (info.getFirstDiscrPos + i) discrs'[i]!
      for i in [0:info.numAlts] do
        let alt ← if i == index then
            mkLambdaFVars params (← mkAppM ``Option.some #[before'])
          else
            lambdaBoundedTelescope args[first + i]! info.altNumParams[i]! fun altParams _ =>
              mkLambdaFVars altParams noneExpr
        newArgs := newArgs.set! (first + i) alt
      let reduced ← whnf (mkAppN term.getAppFn newArgs)
      if let (``Option.some, #[_, val]) := reduced.getAppFnArgs then
        return val
      return before'
    catch _ =>
      return before'
  let hadSelfCall ← IO.mkRef false
  let hasIrreducible ← IO.mkRef false
  let unfolded ← transformSiteCalls site (fun visit sub => do
    hadSelfCall.set true
    let rawArgs := sub.getAppArgs
    if rawArgs.size != siteParams.size then
      return none
    let callArgs ← rawArgs.mapM visit
    let sub' := mkAppN sub.getAppFn callArgs
    if sub'.hasLooseBVars || sub'.hasAnyFVar (fun id => others.any (·.fvarId! == id)) then
      hasIrreducible.set true
      return some sub'
    if ← fits sub' beforeType then
      let rep ← instantiateBefore callArgs
      if ← fits rep beforeType then
        return some rep
      return some before
    hasIrreducible.set true
    return some sub') changed
  let stillHasSelfCall := unfolded.getUsedConstants.any (sourceName · == site)
  return (unfolded, ← hadSelfCall.get, (← hasIrreducible.get) || stillHasSelfCall)

/-- Gives each case of a `match` the result of the next case that fits. -/
private def caseFaults (site : Name) (siteParams : Array Expr) (term : Expr) : MetaM Faults := do
  let some name := term.getAppFn.constName? | return #[]
  let some info ← getMatcherInfo? name | return #[]
  let args := term.getAppArgs
  let first := info.getFirstAltPos
  let count := info.numAlts
  if args.size < first + count then return #[]
  let mut found := #[]
  let limits ← forallBoundedTelescope (← inferType term.getAppFn) (some (first + count)) fun params _ =>
    (params.extract first (first + count)).mapM fun param => do
      forallTelescope (← inferType param) fun _ result => result.getAppArgs.anyM isFixedNumber
  for index in [0:count] do
    let own := args[first + index]!
    let mark? ← lambdaBoundedTelescope own info.altNumParams[index]! fun params before => do
      let type ← inferType before
      unless (← whnf (← inferType type)) == .sort .one do return none
      let kind := .seenCase (index + 1) count
      let changed ← mkLambdaFVars params (raising type before)
      let fault : Fault := {
        kind, before, after := before, subject? := args[info.getFirstDiscrPos]?, isLimit := limits[index]?.getD false
        lctx := ← getLCtx, insts := ← getLocalInstances }
      return some (fault, mkAppN term.getAppFn (args.set! (first + index) changed))
    found := found ++ mark?.toArray
    let fields := info.altNumParams[index]!
    let changes ← lambdaBoundedTelescope own fields fun params before => do
      let mut unfit := #[]
      for step in [1:count] do
        let other := (index + step) % count
        let (after, isWhole, lctx) ← lambdaBoundedTelescope args[first + other]! info.altNumParams[other]! fun others after => do
          if after.hasAnyFVar fun fvar => others.any (·.fvarId! == fvar) then
            if others.size == params.size then
              let changed := after.replaceFVars others params
              if ← fits changed (← inferType before) then return (changed, true, ← getLCtx)
            if let some changed ← withAnyValues? others after then
              let (unfolded, hadSelfCall, hasIrreducible) ←
                unfoldSelfCalls site siteParams term info index params others before changed
              if hadSelfCall && (unfolded == before || hasIrreducible) then
                return (changed, false, ← getLCtx)
              if ← fits unfolded (← inferType before) then return (unfolded, true, ← getLCtx)
            return (after, false, ← getLCtx)
          return (after, true, ← getLCtx)
        if after == before then continue
        let fault : Fault := {
          kind := .wrongCase (index + 1) count, before, after, subject? := args[info.getFirstDiscrPos]?
          parts := #[{ term, position? := some (first + index) }]
          lctx, insts := ← getLocalInstances }
        if isWhole then
          let changed ← mkLambdaFVars params after
          return #[(fault, mkAppN term.getAppFn (args.set! (first + index) changed))]
        unfit := unfit.push (leftOut fault term)
      -- No other result fits this case.
      return unfit.extract 0 1
    found := found ++ changes
  return found

/-- Whether the type of the result, or of another argument than a proof, says the value of the
argument of `type`, a function type. `Vector.get {n : Nat} (xs : Vector α n)` does so with `n`. -/
private def isInTypes (type : Expr) : MetaM Bool := do
  let .forallE name domain body binder := type | return false
  unless body.hasLooseBVar 0 do return false
  withLocalDecl name binder domain fun param =>
    forallTelescopeReducing (body.instantiate1 param) fun later result => do
      if (← Core.betaReduce result).containsFVar param.fvarId! then return true
      later.anyM fun other => do
        let type ← Core.betaReduce (← inferType other)
        return type.containsFVar param.fvarId! && !(← isProp type)

/-- Leaves out the changes of `term : type` that have another type. -/
private def fitting (faults : Faults) (type term : Expr) : MetaM Faults :=
  faults.mapM fun (fault, changed) => do
    return if !fault.fits || !fault.isChange || (← fits changed type) then (fault, changed) else leftOut fault term

/-- The condition when Lean found the decision `value` of it, and `value` holds no condition itself. -/
private def decidedBy? (type value : Expr) : MetaM (Option Expr) := do
  let (``Decidable, #[condition]) := (← whnfR type).getAppFnArgs | return none
  let some name := value.consumeMData.getAppFn.constName? | return none
  let env ← getEnv
  let isWritten := name == ``ite || name == ``dite || isMatcherCore env name
  return if isWritten then none else some condition

/-- What the types of the terms in `args` say. A type that only an instance knows, as that of the `7` in
`(7 : Fin (size + 1))`, is not in the list: the instance computes with it. -/
private def typesIn (args : Array Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  for arg in args do
    arg.forEach fun term => do
      if term.hasLooseBVars || !(term.isFVar || term.getAppFn.isConst) then return
      let usesInstance ← forallTelescope (← inferType term.getAppFn) fun params _ =>
        params.anyM fun param => return (← param.fvarId!.getBinderInfo).isInstImplicit
      unless usesInstance do
        let type ← instantiateMVars (← inferType term)
        if (← isClass? type).isNone then found.modify (·.push type)
  found.get

mutual

/-- Every fault in `term`, which the compiled model computes. -/
private partial def faultsIn (site : Name) (siteParams : Array Expr) (term : Expr) : MetaM Faults := do
  withCopies (← partFaults site siteParams term) term

private partial def partFaults (site : Name) (siteParams : Array Expr) (term : Expr) : MetaM Faults := do
  match term with
  | .mdata data body => rebuild (← faultsIn site siteParams body) fun body => return .mdata data body
  | .lam .. => lambdaBoundedTelescope term 1 fun params body => do
    rebuild (← faultsIn site siteParams body) (mkLambdaFVars params ·) (leavesTerm := true)
  | .letE name type value body nondep =>
    let inValue ← rebuild (← fitting (← faultsOf site siteParams type value) type value) (leavesTerm := true) fun value =>
      return .letE name type value body nondep
    let inValue := inParts inValue #[{ term, position? := some 0 }]
    let inBody ← withLetDecl name type value (nondep := nondep) fun local' => do
      rebuild (← faultsIn site siteParams (body.instantiate1 local')) (leavesTerm := true)
        (mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[local'] ·)
    return inValue ++ inBody
  | .proj type index body => rebuild (← faultsIn site siteParams body) fun body => return .proj type index body
  | .app .. => applicationFaults site siteParams term
  | _ => rootFaults term

/-- Whether an instance argument holds functions of its own, and not only names of instances. Lean
finds the instances that decide a condition again after each change. -/
private partial def isWritten (instance' : Expr) : MetaM Bool := do
  let instance' := instance'.consumeMData
  if (← isClass? (← inferType instance')) == some ``Decidable then return false
  let some name := instance'.getAppFn.constName? | return !instance'.getAppFn.isFVar
  let env ← getEnv
  if env.find? name matches some (.ctorInfo _) then return true
  let args ← instance'.getAppArgs.filterM fun arg => return (← isClass? (← inferType arg)).isSome
  if ← args.anyM isWritten then return true
  return !isInstanceCore env name && !env.isProjectionFn name && instance'.isApp

private partial def applicationFaults (site : Name) (siteParams : Array Expr) (term : Expr) : MetaM Faults := do
  let function := term.getAppFn
  let args := term.getAppArgs
  let mut found ← rootFaults term
  -- A literal is one place. Its instance holds the number again.
  if function.isConstOf ``OfNat.ofNat || function.isConstOf ``Char.ofNat then return found
  found := found ++ (← updateFaults term) ++ (← caseFaults site siteParams term)
    ++ (← decisionFaults site siteParams term) ++ (← boolMarks term) ++ (← callOf term)
  if !function.isConst then
    found := found ++ (← rebuild (← faultsIn site siteParams function) fun function => return mkAppN function args)
  let neutral? := match term.getAppFnArgs with
    | (``Bool.and, #[_, _]) => some ``Bool.true
    | (``Bool.or, #[_, _]) => some ``Bool.false
    | _ => none
  let env ← getEnv
  let isCall := function.constName?.any fun name =>
    !isOfToolchain env name && !isMatcherCore env name && env.find? name matches some (.defnInfo _)
  let mut type ← inferType function
  let mut start := 0
  for position in [0:args.size] do
    unless type.isForall do
      type ← whnf (type.instantiateRevRange start position args)
      start := position
    let .forallE _ domain body binder := type | break
    let arrow := type.instantiateRevRange start position args
    type := body
    if binder.isInstImplicit && !(← isWritten args[position]!) then continue
    let domain := domain.instantiateRevRange start position args
    if let some condition ← decidedBy? domain args[position]! then
      -- `match decision with | isTrue _ => .. | isFalse _ => ..`
      if (← (args.extract 0 position).anyM fun arg => return arg == condition) then continue
      let build changed instance' :=
        fitProofs function <| (args.map (·.replace fun part => if part == condition then some changed else none)).set! position instance'
      let faults ← decided site siteParams term condition args[position]! build
        (← build (mkConst ``True) (mkConst ``instDecidableTrue))
        (← build (mkConst ``False) (mkConst ``instDecidableFalse))
      found := found ++ (← fitting faults (← inferType term) term)
      continue
    let isIndex ← isInTypes arrow
    let put (args : Array Expr) (arg : Expr) :=
      let args := args.set! position arg
      if isIndex then fitProofs function args else return mkAppN function args
    -- The search looks at one side of `a && b` or `a || b` alone, too.
    let others := match neutral? with
      | some value => args.set! (1 - position) (mkConst value)
      | none => args
    let mut inside ← faultsOf site siteParams domain args[position]!
    -- No program can get a number wrong that is only a part of a type.
    let isImplicit := binder.isImplicit || binder.isStrictImplicit
    let isNumeral := args[position]!.isAppOf ``OfNat.ofNat || args[position]!.isRawNatLit
    if isIndex && !(isImplicit && isNumeral) then
      inside := inside.map fun (fault, arg) =>
        if !fault.fits then (fault, arg) else
          let swap := { old := args[position]!, new := arg, alone? := fault.alone? }
          ({ fault with swaps := #[swap] ++ fault.swaps }, arg)
    inside ← rebuild inside (put args) (wrapAlone := put others)
    inside := widen inside term
    let place : Part := { term, position? := some position }
    inside := (inParts inside #[place]).map fun (fault, changed) =>
      ({ fault with argument? := if isCall then fault.argument? <|> some place else fault.argument? }, changed)
    if !inside.isEmpty && isIndex then
      let ofLean := function.constName?.any (isOfToolchain env)
      if isImplicit && ofLean then
        -- The `3` of `Vector Nat 3` is a part of a type, where no program can have a mistake. Other
        -- expressions in a type can hold one, unless the type of an argument only repeats them.
        -- And a constructor such as `Fin.mk` computes nothing with them.
        let isUnused := isNumeral || function.constName?.any (env.find? · matches some (.ctorInfo _))
        let types ← if isUnused then pure #[] else typesIn (args.eraseIdx! position)
        inside := inside.filter fun (fault, _) => !isUnused && !types.any (copies fault.before · > 0)
      inside := (← fitting inside (← inferType term) term).map fun (fault, changed) =>
        ({ fault with isImplicit := isImplicit && (ofLean || !fault.fits) }, changed)
    found := found ++ inside
  -- Now the last part is `term` for each of them, and the first one for a change of `term` itself.
  return inParts found #[{ term }]

/-- The faults in `value : type`, unless it is a type, a proof or an instance. -/
private partial def faultsOf (site : Name) (siteParams : Array Expr) (type value : Expr) : MetaM Faults := do
  if let some condition ← decidedBy? type value then
    return ← decided site siteParams value condition value (fun _ instance' => return instance')
      (mkConst ``instDecidableTrue) (mkConst ``instDecidableFalse)
  let type ← whnfR type
  if type.isSort then return #[]
  if type.isForall then
    if ← forallTelescopeReducing type fun _ result => return result.isSort || result.isProp then return #[]
  if ← isProp type then return #[]
  faultsIn site siteParams value

/-- The faults of a condition that the program decides. -/
private partial def decisionFaults (site : Name) (siteParams : Array Expr) (term : Expr) : MetaM Faults := do
  let function := term.getAppFn
  match term.getAppFnArgs with
  | (``Decidable.decide, #[condition, decision]) =>
    let build condition instance' := return mkApp2 function condition instance'
    decided site siteParams term condition decision build (mkConst ``Bool.true) (mkConst ``Bool.false)
  | (``ite, #[α, condition, decision, yes, no]) =>
    let build condition instance' := return mkAppN function #[α, condition, instance', yes, no]
    decided site siteParams term condition decision build yes no
  | (``dite, #[α, condition, decision, yes, no]) =>
    let retype (branch type : Expr) := match branch with
      | .lam name _ body binder => .lam name type body binder
      | branch => branch
    let build condition instance' :=
      return mkAppN function #[α, condition, instance', retype yes condition, retype no (mkNot condition)]
    let branch (branch proposition : Expr) := (mkApp branch (proofOf proposition)).headBeta
    decided site siteParams term condition decision build (branch yes condition) (branch no (mkNot condition))
  | _ => givenFaults site siteParams term

/-- The faults of a condition that a function takes together with its decision, as `low` does in
`def low (condition : Prop) [Decidable condition]`, or of a condition with parameters. -/
private partial def givenFaults (site : Name) (siteParams : Array Expr) (term : Expr) : MetaM Faults := do
  let function := term.getAppFn
  let args := term.getAppArgs
  -- An instance such as that of `a ∧ b` only repeats the condition that it decides.
  if function.constName?.any (isInstanceCore (← getEnv)) then return #[]
  let mut found := #[]
  for position in [0:args.size] do
    let type ← inferType args[position]!
    let isCondition ← if type.isProp then pure true else if type.isForall then
      forallTelescopeReducing type fun _ result => return result.isProp else pure false
    unless isCondition do continue
    let decision? ← forallTelescopeReducing type fun params _ => do
      let condition := mkAppN args[position]! params
      (Array.range args.size).findM? fun other => do
        if other ≤ position then return false
        let type ← inferType args[other]!
        unless ← (forallTelescopeReducing type fun _ result => return result.isAppOf ``Decidable) do return false
        try isDefEq (← instantiateForall type params) (mkApp (mkConst ``Decidable) condition) catch _ => return false
    let some decision := decision? | continue
    found := found ++ (← forallTelescopeReducing type fun params _ => do
      let build condition instance' := do
        let args := args.set! position (← mkLambdaFVars params condition)
        fitProofs function (args.set! decision (← mkLambdaFVars params instance'))
      let yes ← build (mkConst ``True) (mkConst ``instDecidableTrue)
      let no ← build (mkConst ``False) (mkConst ``instDecidableFalse)
      decided site siteParams term (mkAppN args[position]! params).headBeta
        (mkAppN args[decision]! params).headBeta build yes no)
  return found

private partial def decided (site : Name) (siteParams : Array Expr) (term condition decision : Expr)
    (build : Expr → Expr → MetaM Expr) (yes no : Expr) : MetaM Faults := do
  let lctx ← getLCtx
  let insts ← getLocalInstances
  let fault (kind : Kind) (after : Expr) : Fault := { kind, before := condition, after, lctx, insts }
  let always (kind : Kind) (after changed : Expr) : Fault × Expr :=
    let alone? := some (condition, mkConst ``True)
    ({ fault kind after with swaps := #[{ old := condition, new := after, alone?, isCondition := true }] }, changed)
  let mut found := #[always .alwaysTrue (mkConst ``True) yes, always .alwaysFalse (mkConst ``False) no]
  for (fault, changed) in (← conditionFaults condition) ++ (← insideCondition site siteParams condition) do
    if fault.kind matches .called then
      found := found.push ({ fault with part? := none, parts := fault.parts.push { term := condition } }, term)
      continue
    let changed? ← if fault.fits then withDecision? changed build else pure none
    let part ← searched (fault.part?.getD condition)
    let swap := { old := condition, new := changed, alone? := some (part, mkConst ``True), isCondition := true }
    let fault := { fault with swaps := if fault.fits then #[swap] else #[] }
    found := found.push <| match changed? with
      | some changed => (fault, changed)
      | none => leftOut fault term
  for (part, decision, guards) in ← withSides condition decision do
    found := found ++ (← marksOf term part decision guards)
  found.mapM fun (fault, term) => do
    if !fault.isChange then return (fault, term)
    let part ← searched (fault.part?.getD condition)
    let smallest : Part := { term := fault.part?.getD condition }
    let own? := fault.own? <|> fault.argument? <|> some smallest
    let parts := fault.parts ++ #[smallest, { term := condition }]
    return ({ fault with part? := none, own?, parts, alone? := (← withDecision? part build).map (·, yes) }, term)

/-- The faults of the terms that a condition compares, each with the changed condition. -/
private partial def insideCondition (site : Name) (siteParams : Array Expr) (condition : Expr) : MetaM Faults := do
  let condition := condition.consumeMData
  let function := condition.getAppFn
  let args := condition.getAppArgs
  -- This includes the parts of `∧`, `∨` and `¬`.
  let mut found ← conditionFaults.insideParts condition (insideCondition site siteParams)
  found := found ++ (← definitionFaults condition (insideCondition site siteParams))
  let isCall := function.constName?.any (!isOfToolchain (← getEnv) ·)
  for position in [0:args.size] do
    let arg := args[position]!
    let type ← inferType arg
    if type.isProp || (← isClass? type).isSome then continue
    if condition.isAppOf ``Eq && position == 2 && arg.isConstOf ``Bool.true then continue
    let place : Part := { term := condition, position? := some position }
    let inside := (← faultsOf site siteParams type arg).map fun (fault, arg) =>
      ({ fault with part? := some condition, alone? := none, parts := fault.parts.push place
                    argument? := fault.argument? <|> if isCall then some place else none }, mkAppN function (args.set! position arg))
    found := found ++ widen inside condition
  return found

end

/-! ## A changed type

`def top (n : Nat) : Fin (size + 1) := Fin.last size` computes `size`, and its type repeats it. Such a
change needs another type of the definition, and with it other types in the definitions that call it. -/

private def severalKey : Name := `Strength.several

/-- Several changed definitions, each with its type, in the one term that stands for a change. -/
def several (changes : Array (Name × Expr × Expr)) : Expr :=
  let all := changes.foldr (init := mkConst ``True) fun ((name, type, body) : Name × Expr × Expr) rest => mkLet name type body rest
  .mdata (KVMap.empty.setBool severalKey true) all

/-- The definitions in a term that `several` made, or none for another term. -/
partial def separate (term : Expr) : Array (Name × Expr × Expr) :=
  match term with
  | .mdata data term => if data.getBool severalKey then all term #[] else #[]
  | _ => #[]
where
  all (term : Expr) (found : Array (Name × Expr × Expr)) : Array (Name × Expr × Expr) := match term with
    | .letE name type body rest _ => all rest (found.push (name, type, body))
    | _ => found

/-- Tries the changes that do not fit into `body : type` again, now with the copies in `type`, too. -/
private def withType (site : Name) (params : Array Expr) (type body : Expr) (faults : Faults) : MetaM Faults :=
  faults.mapM fun (fault, same) => do
    if fault.fits then return (fault, same)
    for swap in fault.swaps do
      let changed (new : Expr) : MetaM (Option Expr) := do
        try
          let type' ← swap.apply new type
          if type' == type then return none
          let body' ← swap.apply new body
          unless ← fits body' type' do return none
          return some <| several #[(site, ← mkForallFVars params type', ← mkLambdaFVars params body')]
        catch _ => return none
      let some term ← changed swap.new | continue
      let alone? ← swap.alone?.bindM fun (alone, always) => do
        let some alone ← changed alone | return none
        return (← changed always).map (alone, ·)
      return ({ fault with fits := true, alone?, isBare := false }, term)
    return (fault, same)

/-- The faults in the body of a definition. One that decides `Good n` with the instances of Lean says
nothing new: every place that uses the decision has the faults of `Good n`. -/
private partial def resultFaults (site : Name) (siteParams : Array Expr) (body : Expr) : MetaM Faults := do
  let (``Decidable, #[own]) := (← whnfR (← inferType body)).getAppFnArgs | return ← faultsIn site siteParams body
  let mut term := body.consumeMData
  repeat
    let function := term.getAppFn
    let some name := function.constName? | break
    unless isOfToolchain (← getEnv) name do break
    -- `Nat.decLe a b` gets nothing but the numbers of the condition.
    let isPlain ← term.getAppArgs.allM fun arg => return (← whnfR (← inferType arg)).isConstOf ``Nat
    if isInstanceCore (← getEnv) name || name == ``inferInstance || isPlain then return #[]
    unless [``id, ``cast, ``Eq.mpr, ``Eq.mp].contains name do break
    let some last := term.getAppArgs.back? | break
    let (``Decidable, #[condition]) := (← whnfR (← inferType last)).getAppFnArgs | break
    unless ← isDefEq condition own do break
    term := last.consumeMData
  faultsIn site siteParams body

/-- The faults in the definition `site : type := body`. -/
def bodyFaults (site : Name) (type body : Expr) : MetaM Faults :=
  lambdaTelescope body fun params result => do
    let faults := inParts (← resultFaults site params result) #[{ term := result }]
    let wrap (term : Expr) := if (separate term).isEmpty then mkLambdaFVars params term else return term
    rebuild (← withType site params (← instantiateForall type params) result faults) wrap (leavesTerm := true)

end Strength
