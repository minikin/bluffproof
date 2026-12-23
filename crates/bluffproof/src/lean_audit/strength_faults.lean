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
  deriving Inhabited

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

/-- Shows a changed literal together with the call that it is an argument of. -/
private def widen (faults : Faults) (whole : Expr) : Faults :=
  faults.map fun (fault, term) =>
    if fault.isBare then ({ fault with around? := some (whole, term), isBare := false }, term) else (fault, term)

/-- Builds a term that decides `condition`. Without a way to decide it the term does not compile,
and the report says so. -/
private def withDecision (condition : Expr) (build : Expr → Expr → Expr) : MetaM Expr := do
  try return build condition (← synthInstance (mkApp (mkConst ``Decidable) condition))
  catch _ => return build condition (mkConst `Strength.undecidable)

private def isNumber (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  return type.isConstOf ``Nat || type.isConstOf ``Int

/-- The changes of the operators in a condition: the part before and after, and the condition. -/
private partial def conditionFaults (condition : Expr) : MetaM (Array (Expr × Expr × Expr)) := do
  let condition := condition.consumeMData
  let args := condition.getAppArgs
  let compared (operator : Name) (α a b : Expr) := do
    unless ← isNumber α do return #[]
    let changed ← mkAppOptM operator #[α, none, a, b]
    return #[(condition, changed, changed)]
  let connected (other : Name) (a b : Expr) := do
    let left := (← conditionFaults a).map fun (old, new, a) => (old, new, mkApp2 condition.getAppFn a b)
    let right := (← conditionFaults b).map fun (old, new, b) => (old, new, mkApp2 condition.getAppFn a b)
    let swapped := mkApp2 (mkConst other) a b
    return left ++ right |>.push (condition, swapped, swapped)
  let renamed (other : Name) :=
    let changed := mkAppN (mkConst other condition.getAppFn.constLevels!) args
    #[(condition, changed, changed)]
  match condition.getAppFnArgs with
  | (``LE.le, #[α, _, a, b]) => compared ``LT.lt α a b
  | (``LT.lt, #[α, _, a, b]) => compared ``LE.le α a b
  | (``GE.ge, #[α, _, a, b]) => compared ``GT.gt α a b
  | (``GT.gt, #[α, _, a, b]) => compared ``GE.ge α a b
  -- `(b : Bool) = true` is how Lean reads a `Bool` as a condition. The walk changes the `Bool`.
  | (``Eq, #[_, _, b]) => return if b.isConstOf ``Bool.true then #[] else renamed ``Ne
  | (``Ne, #[_, _, _]) => return renamed ``Eq
  | (``And, #[a, b]) => connected ``Or a b
  | (``Or, #[a, b]) => connected ``And a b
  | (``Not, #[a]) => return (← conditionFaults a).map fun (old, new, a) => (old, new, mkNot a)
  | _ => return #[]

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
  | _ => none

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
  let attempt (after : MetaM Expr) : MetaM Faults := do
    try return #[one (← after)] catch _ => return #[]
  match term with
  | .const name _ => return constant name
  | .lit (.strVal text) => return #[one (mkStrLit (text ++ "x")) true]
  | _ => pure ()
  match term.getAppFnArgs with
  | (``OfNat.ofNat, #[α, .lit (.natVal n), _]) =>
    try
      let mut found := #[]
      if n > 0 then found := found.push (one (← mkNumeral α (n - 1)) true)
      return found.push (one (← mkNumeral α (n + 1)) true)
    catch _ => return #[]
  | (``Char.ofNat, #[.lit (.natVal n)]) =>
    return #[one (mkApp term.getAppFn (mkRawNatLit (n + 1))) true]
  | (``Option.some, #[α, _]) => return #[one (mkApp (mkConst ``Option.none term.getAppFn.constLevels!) α)]
  | (``Min.min, #[α, _, a, b]) => attempt (mkAppOptM ``Max.max #[α, none, a, b])
  | (``Max.max, #[α, _, a, b]) => attempt (mkAppOptM ``Min.min #[α, none, a, b])
  | (name, args) =>
    if let some other := otherOperator? name then
      let #[α, _, _, _, a, b] := args | return #[]
      unless ← isNumber α do return #[]
      return ← attempt (mkAppOptM other #[α, α, none, none, a, b])
    if let some other := otherFunction? name then
      return #[one (mkAppN (mkConst other term.getAppFn.constLevels!) args)]
    return #[]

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

/-- Gives each case of a `match` the result of the next case that fits. -/
private def caseFaults (term : Expr) : MetaM Faults := do
  let some name := term.getAppFn.constName? | return #[]
  let some info ← getMatcherInfo? name | return #[]
  let args := term.getAppArgs
  let first := info.getFirstAltPos
  let count := info.numAlts
  if args.size < first + count then return #[]
  let mut found := #[]
  for index in [0:count] do
    let own := args[first + index]!
    let fields := info.altNumParams[index]!
    let change? ← lambdaBoundedTelescope own fields fun params before => do
      for step in [1:count] do
        let other := (index + step) % count
        let result? ← lambdaBoundedTelescope args[first + other]! info.altNumParams[other]! fun others after => do
          if after.hasAnyFVar fun fvar => others.any (·.fvarId! == fvar) then
            unless others.size == params.size do return none
            let after := after.replaceFVars others params
            return if ← (do isTypeCorrect after) then some after else none
          return some after
        let some after := result? | continue
        if after == before then continue
        let fault : Fault := {
          kind := .wrongCase (index + 1) count, before, after, subject? := args[info.getFirstDiscrPos]?
          lctx := ← getLCtx, insts := ← getLocalInstances }
        return some (fault, ← mkLambdaFVars params after)
      return none
    if let some (fault, changed) := change? then
      found := found.push (fault, mkAppN term.getAppFn (args.set! (first + index) changed))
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

mutual

/-- Every fault in `term`, which the compiled model computes. -/
private partial def faultsIn (term : Expr) : MetaM Faults := do
  match term with
  | .mdata data body => rebuild (← faultsIn body) fun body => return .mdata data body
  | .lam .. => lambdaBoundedTelescope term 1 fun params body => do
    rebuild (← faultsIn body) (mkLambdaFVars params ·) (leavesTerm := true)
  | .letE name type value body nondep =>
    let inValue ← rebuild (← faultsOf type value) (leavesTerm := true) fun value =>
      return .letE name type value body nondep
    let inBody ← withLetDecl name type value (nondep := nondep) fun local' => do
      rebuild (← faultsIn (body.instantiate1 local')) (leavesTerm := true)
        (mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[local'] ·)
    return inValue ++ inBody
  | .proj type index body => rebuild (← faultsIn body) fun body => return .proj type index body
  | .app .. => applicationFaults term
  | _ => rootFaults term

/-- Whether an instance argument holds functions of its own, and not only names of instances. Lean
finds the instances that decide a condition again after each change. -/
private partial def isWritten (instance' : Expr) : MetaM Bool := do
  let some name := instance'.consumeMData.getAppFn.constName? | return false
  let some (.ctorInfo ctor) := (← getEnv).find? name | return false
  return ctor.induct != ``Decidable

private partial def applicationFaults (term : Expr) : MetaM Faults := do
  let function := term.getAppFn
  let args := term.getAppArgs
  let mut found ← rootFaults term
  -- A literal is one place. Its instance holds the number again.
  if function.isConstOf ``OfNat.ofNat || function.isConstOf ``Char.ofNat then return found
  found := found ++ (← updateFaults term) ++ (← caseFaults term) ++ (← decisionFaults term)
  if !function.isConst then
    found := found ++ (← rebuild (← faultsIn function) fun function => return mkAppN function args)
  let neutral? := match term.getAppFnArgs with
    | (``Bool.and, #[_, _]) => some ``Bool.true
    | (``Bool.or, #[_, _]) => some ``Bool.false
    | _ => none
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
    let put (args : Array Expr) (arg : Expr) := return mkAppN function (args.set! position arg)
    -- The search looks at one side of `a && b` or `a || b` alone, too.
    let others := match neutral? with
      | some value => args.set! (1 - position) (mkConst value)
      | none => args
    let mut inside ← rebuild (← faultsOf domain args[position]!) (put args) (wrapAlone := put others)
    if !inside.isEmpty && (← isInTypes arrow) then
      -- The `3` of `Vector Nat 3` is a part of a type, where no program can have a mistake.
      let whole ← inferType term
      inside ← inside.filterM fun (_, changed) => isTypeCorrect changed <&&> do isDefEq (← inferType changed) whole
    found := found ++ widen inside term
  return found

/-- The faults in `value : type`, unless it is a type, a proof or an instance. -/
private partial def faultsOf (type value : Expr) : MetaM Faults := do
  let type ← whnfR type
  if type.isSort then return #[]
  if type.isForall then
    if ← forallTelescopeReducing type fun _ result => return result.isSort || result.isProp then return #[]
  if ← isProp type then return #[]
  faultsIn value

/-- The faults of a condition that the program decides. -/
private partial def decisionFaults (term : Expr) : MetaM Faults := do
  let function := term.getAppFn
  match term.getAppFnArgs with
  | (``Decidable.decide, #[condition, _]) =>
    let build condition instance' := mkApp2 function condition instance'
    decided condition build (mkConst ``Bool.true) (mkConst ``Bool.false)
  | (``ite, #[α, condition, _, yes, no]) =>
    let build condition instance' := mkAppN function #[α, condition, instance', yes, no]
    decided condition build yes no
  | (``dite, #[α, condition, _, yes, no]) =>
    let retype (branch type : Expr) := match branch with
      | .lam name _ body binder => .lam name type body binder
      | branch => branch
    let build condition instance' :=
      mkAppN function #[α, condition, instance', retype yes condition, retype no (mkNot condition)]
    let branch (branch proposition : Expr) := (mkApp branch (proofOf proposition)).headBeta
    decided condition build (branch yes condition) (branch no (mkNot condition))
  | _ => return #[]

private partial def decided (condition : Expr) (build : Expr → Expr → Expr) (yes no : Expr) : MetaM Faults := do
  let lctx ← getLCtx
  let insts ← getLocalInstances
  let fault (kind : Kind) (before after : Expr) : Fault := { kind, before, after, lctx, insts }
  let mut found := #[(fault .alwaysTrue condition (mkConst ``True), yes),
    (fault .alwaysFalse condition (mkConst ``False), no)]
  for (before, after, changed) in ← conditionFaults condition do
    found := found.push ({ fault .replaced before after with part? := some before }, ← withDecision changed build)
  found := found ++ (← insideCondition condition build)
  found.mapM fun (fault, term) => do
    let part ← searched (fault.part?.getD condition)
    return ({ fault with part? := none, alone? := some (← withDecision part build, yes) }, term)

/-- The faults of the terms that a condition compares. Lean finds the decision for each again. -/
private partial def insideCondition (condition : Expr) (build : Expr → Expr → Expr) : MetaM Faults := do
  let condition := condition.consumeMData
  let function := condition.getAppFn
  let args := condition.getAppArgs
  let mut found := #[]
  for position in [0:args.size] do
    let arg := args[position]!
    let type ← inferType arg
    if (← isClass? type).isSome then continue
    if condition.isAppOf ``Eq && position == 2 && arg.isConstOf ``Bool.true then continue
    let put (arg : Expr) := mkAppN function (args.set! position arg)
    if type.isProp then
      -- Inside a part of a condition, `build` only puts the part back.
      found := found ++ (← insideCondition arg fun part _ => put part)
    else
      found := found ++ widen ((← faultsOf type arg).map fun (fault, arg) =>
        ({ fault with part? := some condition, alone? := none }, put arg)) condition
  found.mapM fun (fault, changed) => return (fault, ← withDecision changed build)

end

end Strength
