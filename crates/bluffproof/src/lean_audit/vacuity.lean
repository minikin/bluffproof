/-! Finds rule theorems that say nothing about the model.

The test is the same for every form such a theorem can take: put an arbitrary function in the place
of `evaluate`. What still holds then says nothing about `evaluate`. Two ways to see that it holds:

1. The project's own proof. Everything that depends on `evaluate` is declared again with a function
   nobody knows in its place, the proof too. When the kernel accepts that proof, the statement holds
   for every model.
2. A bounded search with Lean's automation, for a proof that uses the definition without need.

The model of a `@stateful` feature is a machine. There the functions that a person writes for it, such
as `init` and `onAcquire`, are the arbitrary ones, and the generated `step`, `evaluate` and
`Reachable` are declared again on top of them.

Neither can refuse a statement that depends on `evaluate`. Both can miss one that does not: the
question is undecidable, and a search that reaches its limit counts as "not found". -/

namespace Vacuity

open Lean Meta Elab

private def reject (subject : Name) (reason : String) : IO Unit :=
  emit "rejected" [("message", .str s!"VACUOUS_THM:{privateToUserName subject}:{reason}")]

/-! ## The project with an arbitrary model -/

/-- The namespace of the declarations that use an arbitrary function in the place of `evaluate`. -/
private def anyModel : Name := `«any model»

private def twinName (name : Name) : Name := anyModel ++ name

private def originalName (name : Name) : Name := name.replacePrefix anyModel .anonymous

structure Context where
  model : Name
  /-- Whether the model is a machine that runs commands. -/
  machine : Bool
  /-- What an arbitrary function takes the place of. -/
  atoms : Array Name
  /-- The functions whose result a statement can be about. -/
  functions : Array Name
  /-- Those that take no argument, such as `init` without a setup. -/
  constants : Array Name
  /-- Those that give a whole state, such as `init`. -/
  silent : Array Name
  isProject : Name → Bool
  /-- Whether a constant depends on `evaluate`. -/
  depends : IO.Ref (NameMap Bool)
  /-- Whether a constant could be declared again. The result lies in the environment. -/
  twins : IO.Ref (NameMap Bool)
  /-- The theorems of the project, without those that Lean adds. -/
  lemmas : Array Name
  /-- The work that the search may still do for the theorem at hand. -/
  budget : IO.Ref Nat

/-- Most kernel work for one declaration, in thousands. A declaration that needs more counts as one
that depends on the model. -/
private def kernelLimit : Nat := 20000 * 1000

private def Context.evaluate (ctx : Context) : Name := ctx.model ++ `evaluate

private def Context.decoder (ctx : Context) : Name := ctx.model ++ `evalWireJson

/-- The constant that stands for `name`: the types that one command declares, their constructors and
their recursors depend on the model together. -/
private def representative (env : Environment) (name : Name) : Name :=
  let first (name : Name) : Name := match env.find? name with
    | some (.inductInfo info) => info.all.headD name
    | _ => name
  match env.find? name with
  | some (.ctorInfo info) => first info.induct
  | some (.recInfo info) => first (info.all.headD name)
  | _ => first name

private def inductiveTypes (env : Environment) (names : List Name) : Option (List InductiveType) :=
  names.mapM fun name => do
    let some (.inductInfo info) := env.find? name | none
    let ctors ← info.ctors.mapM fun ctor => return { name := ctor, type := (← env.find? ctor).type }
    return { name, type := info.type, ctors }

/-- The constants in the declaration of `name`, which is its own representative. -/
private def usedBy (env : Environment) (name : Name) : Array Name :=
  match env.find? name with
  | some (.inductInfo info) => ((inductiveTypes env info.all).getD []).toArray.flatMap fun type =>
      type.type.getUsedConstants ++ type.ctors.toArray.flatMap (·.type.getUsedConstants)
  | some info =>
    info.type.getUsedConstants ++ (info.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
  | none => #[]

private partial def Context.dependsOnModel (ctx : Context) (name : Name) : MetaM Bool := do
  if ctx.atoms.contains name then return true
  unless ctx.isProject name do return false
  let env ← getEnv
  let name := representative env name
  if let some known := (← ctx.depends.get).find? name then return known
  -- Only an inductive type meets itself again.
  ctx.depends.modify (·.insert name false)
  let found ← (usedBy env name).anyM ctx.dependsOnModel
  ctx.depends.modify (·.insert name found)
  return found

/-- `expr` about the arbitrary model. -/
private partial def Context.twin (ctx : Context) (expr : Expr) : MetaM Expr := do
  let used := expr.getUsedConstants
  let moved ← used.filterM ctx.dependsOnModel
  if moved.isEmpty then return expr
  let rec go (expr : Expr) : Expr := expr.replace fun
    | .const name levels => if moved.contains name then some (.const (twinName name) levels) else none
    | .proj type index value =>
      if moved.contains type then some (.proj (twinName type) index (go value)) else none
    | _ => none
  return go expr

/-- `expr` as the project writes it. -/
private partial def original (expr : Expr) : Expr :=
  expr.replace fun
    | .const name levels => some (.const (originalName name) levels)
    | .proj type index value => some (.proj (originalName type) index (original value))
    | _ => none

/-- Declares `name` again about the arbitrary model. False when it does not hold for one, when a
constant it uses does not, or when the kernel gives up. -/
private partial def Context.declare (ctx : Context) (name : Name) : MetaM Bool := do
  if ctx.atoms.contains name then return true
  unless ← ctx.dependsOnModel name do return true
  let env ← getEnv
  let name := representative env name
  if let some known := (← ctx.twins.get).find? name then return known
  -- Only an inductive type meets itself again.
  ctx.twins.modify (·.insert name true)
  let made ← (usedBy env name).allM ctx.declare <&&> add name
  ctx.twins.modify (·.insert name made)
  return made
where
  add (name : Name) : MetaM Bool := do
    let twin := twinName name
    let some info := (← getEnv).find? name | return false
    let type ← ctx.twin info.type
    let declaration ← match info with
      | .defnInfo info =>
        pure <| .defnDecl { info with name := twin, type, value := ← ctx.twin info.value, all := [twin] }
      | .thmInfo info =>
        pure <| .thmDecl { info with name := twin, type, value := ← ctx.twin info.value, all := [twin] }
      | .inductInfo info =>
        let types ← ((inductiveTypes (← getEnv) info.all).getD []).mapM fun type => return {
          name := twinName type.name
          type := ← ctx.twin type.type
          ctors := ← type.ctors.mapM fun ctor =>
            return { name := twinName ctor.name, type := ← ctx.twin ctor.type } }
        pure <| .inductDecl info.levelParams info.numParams types info.isUnsafe
      | _ => return false
    let .ok env := (← getEnv).addDeclCore kernelLimit.toUSize 0 declaration none | return false
    setEnv env
    if let .inductInfo info := info then
      -- The search takes assumptions apart with it.
      discard <| info.all.allM fun type => ctx.declare (mkCasesOnName type)
    return true

/-- Prepares the arbitrary model. -/
def Context.new (model : Name) (isProject : Name → Bool) (machine : Bool) : MetaM (Option Context) := do
  let env ← getEnv
  let lemmas := env.header.moduleData.filter (·.constNames[0]?.any isProject) |>.flatMap fun data =>
    data.constNames.filter fun name =>
      (env.find? name matches some (.thmInfo _)) && !(privateToUserName name).isInternalDetail
  let atoms := if machine then machineFunctions env model else #[model ++ `evaluate]
  let mut constants := #[]
  let mut silent := #[]
  for atom in atoms do
    let some info := env.find? atom | return none
    unless info.type.isForall do constants := constants.push atom
    if info.type.getForallBody.isConstOf (model ++ `State) then silent := silent.push atom
    let declaration := .axiomDecl {
      name := twinName atom, levelParams := info.levelParams, type := info.type, isUnsafe := false }
    let .ok env := (← getEnv).addDeclCore 0 0 declaration none | return none
    setEnv env
  let generated := if machine then [`step, `runFrom, `evaluate, `evalWireJson] else [`evalWireJson]
  return some {
    model, machine, atoms, constants, silent, isProject, lemmas
    functions := atoms ++ generated.toArray.map (model ++ ·)
    depends := ← IO.mkRef {}, twins := ← IO.mkRef {}, budget := ← IO.mkRef 0 }

/-! ## The search -/

/-- Most work of one try, in thousands of Lean's heartbeats. They count allocations and not time,
so the answer is the same on every computer. -/
private def searchLimit : Nat := 10000 * 1000

/-- Most work of all tries for one theorem. A theorem that needs more passes. -/
private def theoremLimit : Nat := 4 * searchLimit

/-- Runs `try_` and keeps its effects only when it succeeds. An error or the limit ends this try and
no other one. A try inside another one gets no more than what is left of that one. -/
private def attempt (try_ : MetaM Bool) (limit := searchLimit) : MetaM Bool := do
  let outer ← readThe Core.Context
  let left := outer.initHeartbeats + outer.maxHeartbeats - (← IO.getNumHeartbeats)
  let limit := if outer.maxHeartbeats == 0 then limit else min limit left
  if limit == 0 then return false
  let saved ← saveState
  let done ← withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := limit }) <|
    tryCatchRuntimeEx try_ fun _ => return false
  unless done do saved.restore
  return done

private def closedBy (goal : MVarId) (tactic : MetaM Syntax) : MetaM Bool := attempt do
  let tactic ← tactic
  let remaining ← Term.TermElabM.run' <| Term.withoutErrToSorry <|
    Tactic.run goal (Tactic.withoutRecover (Tactic.evalTactic tactic))
  return remaining.isEmpty && (← goal.isAssigned)

/-- Whether the kernel accepts what the tactics made for `goal`. -/
private def isProved (goal : MVarId) : MetaM Bool := goal.withContext do
  let proof ← instantiateMVars (mkMVar goal)
  -- A tactic can close a goal with a placeholder after an error.
  if proof.hasSorry || proof.hasMVar then return false
  match Kernel.check (← getEnv) (← getLCtx) proof with
  | .ok type => isDefEq type (← goal.getType)
  | .error _ => return false

/-- How many values a type without data has, or 2 for `Option`. -/
private def variants? (type : Expr) : MetaM (Option Nat) := do
  let type ← whnf type
  let .const name _ := type.getAppFn | return none
  if name == ``Option then return some 2
  let some (.inductInfo info) := (← getEnv).find? name | return none
  if info.type.isProp || info.numIndices > 0 || info.numParams > 0 then return none
  let env ← getEnv
  let isEnum := info.ctors.all fun ctor => match env.find? ctor with
    | some (.ctorInfo ctor) => ctor.numFields == 0
    | _ => false
  return if isEnum && info.ctors.length ≤ 12 then some info.ctors.length else none

private partial def collect (select : Expr → Bool) (expr : Expr) (found : Array Expr := #[]) : Array Expr :=
  if select expr then
    if found.contains expr then found else found.push expr
  else match expr with
    | .app function argument => collect select argument (collect select function found)
    | .lam _ type body _ | .forallE _ type body _ => collect select body (collect select type found)
    | .letE _ type value body _ => collect select body (collect select value (collect select type found))
    | .mdata _ inner | .proj _ _ inner => collect select inner found
    | _ => found

private def Context.isModel (ctx : Context) (expr : Expr) : Bool :=
  ctx.functions.any fun name => !ctx.constants.contains name && expr.isConstOf (twinName name)

private def Context.isCall (ctx : Context) (expr : Expr) : Bool :=
  (expr.isApp && ctx.isModel expr.getAppFn) || ctx.constants.any fun name => expr.isConstOf (twinName name)

/-- A variable, what the model returns, or a field of one of them. -/
private partial def Context.isValue (ctx : Context) (env : Environment) : Expr → Bool
  | .fvar _ => true
  | .proj _ _ value | .mdata _ value => ctx.isValue env value
  | expr@(.app _ value) => ctx.isCall expr ||
      -- An operator such as `∈` is a field of its class.
      (expr.getAppFn.constName?.any (fun name => (env.getProjectionFnInfo? name).any (!·.fromClass))
        && ctx.isValue env value)
  | _ => false

/-- What stands in the assumptions and the conclusion of `goal`. -/
private def statements (goal : MVarId) : MetaM (Array Expr) := goal.withContext do
  let mut found := #[← instantiateMVars (← goal.getType)]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && (← isProp decl.type) then
      found := found.push (← instantiateMVars decl.type)
  return found

/-- Closes `goal` without cases. -/
private def closesDirectly (goal : MVarId) : MetaM Bool := do
  for tactic in [`(tactic| trivial), `(tactic| rfl), `(tactic| omega), `(tactic| simp_all), `(tactic| decide)] do
    if ← closedBy goal tactic then return true
  return false

private def closesOutright (goal : MVarId) : MetaM Bool :=
  closesDirectly goal <||> closedBy goal `(tactic| grind)

/-- Closes `goal` for each value of the variables, and stops at the first it cannot close. -/
private partial def closesCases (goal : MVarId) : List Expr → MetaM Bool
  | [] => closesOutright goal
  | value :: rest => do
    let cases ← goal.cases value.fvarId!
    cases.allM fun case => closesCases case.mvarId (rest.map case.subst.apply)

/-- The variables, results and fields in `goal`, those of the model first. -/
private def Context.values (ctx : Context) (goal : MVarId) : MetaM (Array Expr) := goal.withContext do
  let env ← getEnv
  let select := fun expr => !expr.hasLooseBVars && ctx.isValue env expr
  let found := (← statements goal).foldl (fun found expr => collect select expr found) #[]
  let (model, others) := found.partition fun value => (value.find? ctx.isCall).isSome
  return model ++ others

/-- Closes `goal` by cases on at most 48 combinations of its enums, booleans and optional values. -/
private def Context.closesByCases (ctx : Context) (goal : MVarId) : MetaM Bool := goal.withContext do
  let mut values := #[]
  let mut combinations := 1
  for value in ← ctx.values goal do
    if let some count ← variants? (← inferType value) then
      if combinations * count ≤ 48 then
        values := values.push value
        combinations := combinations * count
  if values.isEmpty then return false
  attempt (limit := theoremLimit) do
    let lctx ← getLCtx
    let hypotheses := lctx.getFVarIds.filter fun id => !(lctx.get! id).isImplementationDetail
    let (variables, rest) := values.partition (·.isFVar)
    let (_, generalized, goal) ← goal.generalizeHyp (rest.map fun expr => { expr }) hypotheses
    closesCases goal (generalized.map mkFVar ++ variables).toList

/-- Closes `goal`, whose conclusion is an inductive proposition of the project, with one of its
constructors. -/
private def Context.closesByConstructor (ctx : Context) (goal : MVarId) : MetaM Bool := goal.withContext do
  let .const name levels := (← goal.getType).getAppFn | return false
  let some (.inductInfo info) := (← getEnv).find? name | return false
  unless ctx.isProject (originalName name) do return false
  info.ctors.anyM fun ctor => attempt do
    (← goal.apply (.const ctor levels)).allM closesOutright

/-- Closes `goal`, which says that some value exists, with a value that stands in it. -/
private partial def Context.closesByWitness (ctx : Context) (goal : MVarId) (depth : Nat := 2) : MetaM Bool :=
  goal.withContext do
    let_expr f@Exists type property := (← instantiateMVars (← goal.getType)) | return false
    if depth == 0 then return false
    (← ctx.values goal).anyM fun value => do
      unless ← isDefEq (← inferType value) type do return false
      attempt do
        let rest ← mkFreshExprSyntheticOpaqueMVar (property.beta #[value])
        goal.assign (mkApp4 (.const ``Exists.intro f.constLevels!) type property value rest)
        closesOutright rest.mvarId! <||> ctx.closesByWitness rest.mvarId! (depth - 1)

/-- Whether `type` is that of an input, or of a state of a machine. -/
private def Context.isInput (ctx : Context) (type : Expr) : Bool :=
  type.isConstOf (ctx.model ++ `SpecInput) || (ctx.machine && type.isConstOf (ctx.model ++ `State))

/-- Closes `goal`, which compares two inputs or two states, by their fields. -/
private def Context.closesByFields (ctx : Context) (goal : MVarId) : MetaM Bool := attempt do
  let some goal ← goal.withContext do
    let mut goal := goal
    for decl in ← getLCtx do
      if ctx.isInput decl.type then
        let #[case] ← goal.cases decl.fvarId | return none
        goal := case.mvarId
    return some goal | return false
  closesOutright (← substVars goal)

/-- What the theorem `lemma_` of Lean says about `args`. -/
private def fact? (lemma_ : Name) (args : Array (Option Expr)) : MetaM (Option Expr) :=
  try some <$> mkAppOptM lemma_ args catch _ => return none

/-- As `collect`, with the parts of what it finds. It leaves out what stands under a binder. -/
private partial def collectAll (select : Expr → Bool) (expr : Expr) (found : Array Expr := #[]) : Array Expr :=
  (collect (fun expr => !expr.hasLooseBVars && select expr) expr).foldl (init := found) fun found part =>
    if found.contains part then found
    else part.getAppArgs.foldl (fun found arg => collectAll select arg found) (found.push part)

/-- What Lean's arithmetic does not know about the products and quotients in `goal`. A product is
compared with the products of the values that the statement compares its factors with. -/
private def arithmeticFacts (goal : MVarId) : MetaM (Array Expr) := do
  let all ← statements goal
  let select (found : Expr → Bool) : Array Expr := all.foldl (fun exprs expr => collectAll found expr exprs) #[]
  let isOpen (expr : Expr) : Bool := expr.nat?.isNone && expr.int?.isNone
  let compared := select (fun expr => [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].any (expr.isAppOfArity · 4))
    |>.map fun expr => (expr.getArg! 2, expr.getArg! 3)
  let others (factor : Expr) : Array Expr := compared.filterMap fun (lhs, rhs) =>
    if lhs == factor then some rhs else if rhs == factor then some lhs else none
  let mut facts := #[]
  for expr in select fun expr => [``HMul.hMul, ``HPow.hPow, ``HDiv.hDiv, ``HMod.hMod].any (expr.isAppOfArity · 6) do
    let (lhs, rhs) := (expr.getArg! 4, expr.getArg! 5)
    let type ← whnfR (← inferType expr)
    let isNat := type.isConstOf ``Nat
    unless isNat || type.isConstOf ``Int do continue
    let isSquare := if expr.isAppOf ``HPow.hPow then rhs.nat? == some 2 else expr.isAppOf ``HMul.hMul && lhs == rhs
    if isSquare then
      facts := facts.push (← fact? (if isNat then ``Nat.le_mul_self else ``Int.sq_nonneg) #[some lhs])
    else if expr.isAppOf ``HMul.hMul && isOpen lhs && isOpen rhs then
      unless isNat do facts := facts.push (← fact? ``Int.mul_nonneg #[some lhs, some rhs])
      for other in others rhs do
        for (small, large) in [(rhs, other), (other, rhs)] do
          facts := facts.push <| ← if isNat then fact? ``Nat.mul_le_mul_left #[some small, some large, some lhs]
            else fact? ``Int.mul_le_mul_of_nonneg_left #[some small, some large, some lhs]
      for other in others lhs do
        for (small, large) in [(lhs, other), (other, lhs)] do
          facts := facts.push <| ← if isNat then fact? ``Nat.mul_le_mul_right #[some small, some large, some rhs]
            else fact? ``Int.mul_le_mul_of_nonneg_right #[some small, some large, some rhs]
    else if isNat && isOpen rhs && !expr.isAppOf ``HPow.hPow then
      for name in [``Nat.div_le_self, ``Nat.div_mul_le_self, ``Nat.div_add_mod, ``Nat.mod_lt] do
        facts := facts.push (← fact? name #[some lhs, some rhs])
  return facts.filterMap id |>.extract 0 24

/-- `goal` with these facts as assumptions. -/
private def withFacts (goal : MVarId) : MetaM MVarId := goal.withContext do
  let mut goal := goal
  for fact in ← arithmeticFacts goal do
    goal := (← (← goal.assert `fact (← inferType fact) fact).intro1).2
  return goal

/-- Closes `goal` with the equations of the project's recursive functions in it, and with the
project's theorems about them that are not about the model. -/
private def Context.closesByLemmas (ctx : Context) (goal : MVarId) : MetaM Bool := do
  let env ← getEnv
  let used := (← statements goal).flatMap (·.getUsedConstants)
  let functions ← used.toList.eraseDups.toArray.filterM fun name => do
    pure (ctx.isProject name) <&&> isRecursiveDefinition name
  if functions.isEmpty then return false
  let lemmas ← ctx.lemmas.filterM fun name => do
    let some info := env.find? name | return false
    pure (info.type.getUsedConstants.any functions.contains) <&&> return !(← ctx.dependsOnModel name)
  let names := functions ++ lemmas.extract 0 12
  let simps : MetaM Syntax := do
    let params ← names.mapM fun name => `(Parser.Tactic.simpLemma| $(mkCIdent name):ident)
    `(tactic| simp_all [$params,*])
  let grinds (names : Array Name) : MetaM Syntax := do
    let params ← names.mapM fun name => `(Parser.Tactic.grindParam| $(mkCIdent name):ident)
    `(tactic| grind [$params,*])
  closedBy goal simps <||> closedBy goal (grinds functions) <||> closedBy goal (grinds names)
    <||> (names.extract functions.size names.size).anyM fun name => closedBy goal (grinds (functions.push name))

/-- Whether the search finds a proof of `goal`. -/
private def Context.proves (ctx : Context) (goal : MVarId) : MetaM Bool := withoutModifyingState do
  let before ← IO.getNumHeartbeats
  let found ← attempt (limit := ← ctx.budget.get) do
    let rest ← withFacts goal
    (closesDirectly rest <||> ctx.closesByCases rest <||> closedBy rest `(tactic| grind)
      <||> ctx.closesByConstructor rest <||> ctx.closesByWitness rest <||> ctx.closesByFields rest
      <||> ctx.closesByLemmas rest) <&&> attempt (isProved goal)
  let spent := (← IO.getNumHeartbeats) - before
  ctx.budget.modify (· - spent)
  return found

/-! ## What a statement says -/

/-- Whether the text of a definition replaces its name before the search. -/
private def Context.unfolds (ctx : Context) (name : Name) : MetaM Bool := do
  let env ← getEnv
  let name := originalName name
  let some (.defnInfo _) := env.find? name | return false
  return ctx.isProject name && !ctx.atoms.contains name && name != ctx.decoder
    && !(privateToUserName name).isInternalDetail
    && !env.isProjectionFn name && !isInstanceCore env name && !(← isRecursiveDefinition name)

private def Context.expand (ctx : Context) (type : Expr) : MetaM Expr := do
  let mut type := type
  -- A definition can use another one.
  for _ in [0:20] do
    let names ← type.getUsedConstants.filterM ctx.unfolds
    if names.isEmpty then break
    type ← Core.betaReduce (← deltaExpand type names.contains)
  zetaReduce type

/-- The one constructor of a structure of the project, or of an inductive type like one. -/
private def Context.constructor? (ctx : Context) (type : Expr) : MetaM (Option ConstructorVal) := do
  let env ← getEnv
  let .const name _ := type.getAppFn | return none
  let some (.inductInfo info) := env.find? name | return none
  unless ctx.isProject (originalName name) && !info.isRec do return none
  let [ctor] := info.ctors | return none
  let some (.ctorInfo ctor) := env.find? ctor | return none
  return some ctor

/-- The types of the fields of a value of `type`, with the constructor's own variables. -/
private def withFields (type : Expr) (ctor : ConstructorVal) (next : Array Expr → MetaM α) : MetaM α := do
  let args := type.getAppArgs.extract 0 ctor.numParams
  forallTelescope (← instantiateForall (ctor.instantiateTypeLevelParams type.getAppFn.constLevels!) args)
    fun fields _ => next fields

/-- Whether a value of `type` carries assumptions: a proof in a field, or in a field of a field. -/
private partial def Context.carriesProofs (ctx : Context) (type : Expr) (depth : Nat := 4) : MetaM Bool := do
  if depth == 0 then return false
  let type ← whnfR type
  if [``And, ``Exists, ``Subtype, ``PSigma, ``Sigma, ``Prod].any type.isAppOf then return true
  let some ctor ← ctx.constructor? type | return false
  if ← isProp type then return true
  withFields type ctor fun fields => fields.anyM fun field => do
    let type ← inferType field
    isProp type <||> ctx.carriesProofs type (depth - 1)

/-- Takes structures among the variables and assumptions apart and puts the model's result in the
place of a variable that only names it. `none` when that shows a contradiction. -/
private partial def Context.takeApart (ctx : Context) (goal : MVarId) : MetaM (Option MVarId) := goal.withContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if ← ctx.carriesProofs type then
      let cases? ← try pure (some (← goal.cases decl.fvarId)) catch _ => pure none
      match cases? with
      | some #[] => return none
      | some #[case] => return ← ctx.takeApart case.mvarId
      | _ => continue
    let some (_, lhs, rhs) := type.eq? | continue
    if (lhs.isFVar && mentions rhs) || (rhs.isFVar && mentions lhs) then
      if let some goal ← try pure (some (← Meta.subst goal decl.fvarId)) catch _ => pure none then
        return ← ctx.takeApart goal
  return some goal
where
  mentions (expr : Expr) : Bool := (expr.find? ctx.isCall).isSome

private def mentionsTwin (expr : Expr) : Bool :=
  expr.getUsedConstants.any anyModel.isPrefixOf

/-- Whether an assumption gives `value` one of finitely many written values. -/
private partial def fixes (value : FVarId) (type : Expr) : Bool :=
  match_expr type with
  | Eq _ lhs rhs => (lhs == .fvar value && !rhs.hasFVar) || (rhs == .fvar value && !lhs.hasFVar)
  | Or lhs rhs => fixes value lhs && fixes value rhs
  | Membership.mem _ _ _ list element =>
    element == .fvar value && !list.hasFVar && list.isAppOf ``List.cons
  | _ => false

/-- What one part of the conclusion says under the assumptions. -/
private inductive Content where
  /-- Neither the part with its definitions unfolded nor an assumption with content is about the model. -/
  | noModel
  /-- It uses the model for written inputs only. -/
  | fixedInput
  /-- It is only about the state inside a machine, which nothing outside can see. -/
  | hiddenState
  /-- It says that there are inputs with some result, and not which ones. -/
  | someInput
  /-- It holds for an arbitrary model. -/
  | anyModel
  /-- It holds for an arbitrary model because of an assumption about every input. -/
  | assumed (law : String)
  /-- The search finds no proof, but the project's own proof does not use the model. -/
  | unusedModel
  | something
  deriving Inhabited

/-- The parts of a conclusion: the sides of `∧` and the fields of a structure of the project. -/
private partial def Context.parts (ctx : Context) (type : Expr) : MetaM (Array Expr) := do
  let type := type.consumeMData.headBeta
  if type.isAppOfArity ``And 2 then
    return (← ctx.parts type.appFn!.appArg!) ++ (← ctx.parts type.appArg!)
  if type.isForall then
    return ← forallTelescope type fun vars body => do (← ctx.parts body).mapM (mkForallFVars vars)
  let .const name _ := type.getAppFn | return #[type]
  if ← ctx.unfolds name then
    let expanded := (← deltaExpand type (· == name)).headBeta
    let found ← ctx.parts expanded
    -- A definition that is one part keeps its name in messages.
    return if found.size == 1 then #[type] else found
  let some ctor ← ctx.constructor? type | return #[type]
  if ctor.numFields == 0 then return #[type]
  withFields type ctor fun fields => do
    let types ← fields.mapM inferType
    if types.any fun type => fields.any fun field => type.containsFVar field.fvarId! then return #[type]
    return (← types.mapM ctx.parts).flatten

/-- The goal of `statement` with its variables and assumptions taken apart. -/
private def Context.goalOf (ctx : Context) (statement : Expr) : MetaM (Option MVarId) := withLCtx {} #[] do
  let goal ← mkFreshExprSyntheticOpaqueMVar (← ctx.expand statement)
  ctx.takeApart (← goal.mvarId!.intros).2

/-- Assumptions of `goal` that state something about the model for every input. -/
private def Context.laws (ctx : Context) (goal : MVarId) : MetaM (Array LocalDecl) := goal.withContext do
  let mut found := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && (← isProp decl.type)
        && (decl.type.find? fun expr => ctx.isCall expr && expr.getAppArgs.any (·.hasLooseBVars)).isSome then
      found := found.push decl
  return found

private def Context.isReachable (ctx : Context) (expr : Expr) : Bool :=
  ctx.machine && expr.getAppFn.isConstOf (twinName (ctx.model ++ `Reachable))

/-- Whether a value of `type` can stand for any point in the life of a machine: a state, a sequence
of commands, or a structure with one. A theorem without such a variable is about the first command
only. -/
private partial def Context.isMoment (ctx : Context) (type : Expr) (depth : Nat := 4) : MetaM Bool := do
  if depth == 0 then return false
  let type ← whnfR type
  if ctx.isInput type then return true
  if type.getAppNumArgs == 1 && type.appArg!.isConstOf (ctx.model ++ `Command) then return true
  let some ctor ← ctx.constructor? type | return false
  withFields type ctor fun fields => fields.anyM fun field => do ctx.isMoment (← inferType field) (depth - 1)

/-- Whether `expr` holds something of a machine that shows outside: what a command returns, what
`observe` gives, or the equality of two whole states. -/
private def Context.shows (ctx : Context) (expr : Expr) : Bool :=
  let isState (type : Expr) : Bool := type.isConstOf (ctx.model ++ `State)
  let isNext : Expr → Bool
    | .proj ``Prod 0 _ => true
    | expr => expr.isAppOfArity ``Prod.fst 3 && isState expr.appFn!.appFn!.appArg!
  let visible := expr.replace fun expr => if isNext expr then some (mkConst ``True) else none
  let isStates (expr : Expr) : Bool :=
    expr.isAppOfArity ``Eq 3 && isState expr.appFn!.appFn!.appArg! && (expr.find? ctx.isCall).isSome
  let isSilent (expr : Expr) : Bool := ctx.silent.any fun name => expr.getAppFn.isConstOf (twinName name)
  (expr.find? isStates).isSome || (visible.find? fun expr => ctx.isCall expr && !isSilent expr).isSome

/-- What `goal` says, as far as its form shows it. -/
private def Context.form (ctx : Context) (goal : MVarId) : MetaM (Option Content) := goal.withContext do
  let inputs ← (← getLCtx).getFVarIds.filterM fun id => return ctx.isInput (← id.getType)
  let mut fixed := #[]
  let mut restricted := false
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    unless ← isProp type do continue
    fixed := fixed ++ inputs.filter (fixes · type)
    if mentionsTwin type && !ctx.isReachable type then
      let alone ← mkFreshExprSyntheticOpaqueMVar type
      unless ← ctx.proves (← alone.mvarId!.tryClear decl.fvarId) do restricted := true
  let target ← instantiateMVars (← goal.getType)
  unless restricted || mentionsTwin target do return some .noModel
  if ctx.machine && !(← statements goal).any ctx.shows then return some .hiddenState
  let values ← (← getLCtx).getFVarIds.filterM fun id => do
    if fixed.contains id || (← isProof (.fvar id)) then return false
    pure !ctx.machine <||> ctx.isMoment (← id.getType)
  let varies (expr : Expr) : Bool := values.any expr.containsFVar
  let calls := (← statements goal).foldl (fun found expr => collect ctx.isCall expr found) #[]
  if calls.any (·.getAppArgs.any varies) then return none
  -- The model can also be applied to the items of a list, as in `inputs.map evaluate`. A claim that
  -- some input exists is an example.
  let claim := target.replace fun expr => if expr.isAppOf ``Exists then some (mkConst ``True) else none
  let isInner (expr : Expr) : Bool := ctx.isModel expr || (ctx.isCall expr && expr.getAppArgs.any (·.hasLooseBVars))
  let hasInner (expr : Expr) : Bool := collect (fun expr => ctx.isCall expr || ctx.isModel expr) expr |>.any isInner
  if hasInner claim && varies claim then return none
  -- The items can also stand in an assumption, as in `out ∈ inputs.map evaluate`.
  let assumed := (← statements goal).toList.drop 1 |>.any fun type => hasInner type && varies type
  if assumed && varies target then return none
  return some (if hasInner target then .someInput else .fixedInput)

private def Context.show (ctx : Context) (expr : Expr) : MetaM String := do
  let format ← withTheReader Core.Context ({ · with currNamespace := ctx.model }) <|
    withOptions (pp.mvars.set · false) <| ppExpr (original expr)
  -- Lean marks a name that the text cannot use with `✝`.
  let words := ((format.pretty (width := 1000)).replace "✝" "").splitToList (·.isWhitespace) |>.filter (· != "")
  let text := " ".intercalate words
  return if text.length ≤ 160 then s!"`{text}`" else s!"`{text.take 160}...`"

/-- What a statement about the arbitrary model says. `holds` when its proof was accepted. -/
private def Context.content (ctx : Context) (statement : Expr) (holds : Bool) : MetaM Content :=
  withoutModifyingState do
    let some goal ← ctx.goalOf statement | return .anyModel
    if let some form ← ctx.form goal then return form
    let found ← ctx.proves goal
    unless holds || found do return .something
    let laws ← ctx.laws goal
    if laws.isEmpty then return if found then .anyModel else .unusedModel
    let without ← laws.foldrM (fun decl goal => goal.tryClear decl.fvarId) goal
    if ← ctx.proves without then return .anyModel
    return .assumed (← goal.withContext do ctx.show laws[0]!.type)

/-! ## The verdict -/

/-- Whether the assumptions `vars` cannot all hold, whatever the model does. -/
private def Context.contradicts (ctx : Context) (vars : Array Expr) : MetaM Bool := withoutModifyingState do
  let some goal ← ctx.goalOf (← mkForallFVars vars (mkConst ``False)) | return true
  ctx.proves goal

private def Context.contradiction? (ctx : Context) (vars : Array Expr) : MetaM (Option String) := do
  let assumptions ← vars.filterM fun var => do
    isProof var <||> ctx.carriesProofs (← ctx.expand (← inferType var))
  if assumptions.isEmpty || !(← ctx.contradicts vars) then return none
  let values ← vars.filterM fun var => return !assumptions.contains var
  for var in assumptions do
    let type ← inferType var
    if type.hasFVar && (assumptions.any fun other => type.containsFVar other.fvarId!) then continue
    if ← ctx.contradicts (values.push var) then
      return some s!"{← ctx.show type} {if ← isProp type then "can never hold" else "has no value"}"
  let shown ← assumptions.mapM fun var => do ctx.show (← inferType var)
  return some s!"{", ".intercalate shown.toList} can never hold together"

/-- What a theorem has to be about, in a message. -/
private def Context.subject (ctx : Context) : String :=
  if ctx.machine then "any command" else "`evaluate`"

/-- Says what is empty about `part`. `under` stands after what holds only with assumptions. -/
private def Context.describe (ctx : Context) (under : String) (part : Expr) : Content → MetaM String
  | .noModel => return s!"{← ctx.show part} {if mentionsTwin part then "does not depend on" else "is not about"} {ctx.subject}"
  | .fixedInput =>
    let what := if ctx.machine then "the first command after the start" else "inputs that are written out"
    return s!"{← ctx.show part} is only about {what}"
  | .hiddenState => return s!"{← ctx.show part} is only about the state inside the model, which no implementation shows"
  | .someInput => return s!"{← ctx.show part} says that some inputs have this result, but not which ones"
  | .anyModel => return s!"{← ctx.show part} holds for any model{under}"
  | .unusedModel =>
    let doubt := if under.isEmpty then "" else ". Check that some input meets all assumptions"
    return s!"{← ctx.show part} holds for any model{under}, because its proof never uses what {ctx.subject} does{doubt}"
  | .assumed law =>
    return s!"{← ctx.show part} follows from the assumption {law}, which is itself a claim about every input"
  | .something => return ""

/-- One command of a machine, as a call in a message. -/
private def Context.command (ctx : Context) : String :=
  ctx.atoms[1]?.elim "step" (·.getString!)

private def Context.fixNoModel (ctx : Context) : String :=
  if ctx.machine then s!"State what a command returns, as in `({ctx.command} ...).2`, or what `observe` shows"
  else "State what `evaluate input` returns"
private def Context.fixFixed (ctx : Context) : String :=
  if ctx.machine then "State it for every state, with `(h : Reachable setup state)`. For what holds only at the start, use `evaluate` with first commands and `:: rest` after them"
  else "State it for every `input`, with conditions on its fields. A single input belongs in a scenario"
private def fixSome := "Name the inputs, as in `evaluate { input with ... }`. A single example belongs in a scenario"
private def fixContradiction := "Assume only what some input can meet"
private def Context.fixAny (ctx : Context) : String :=
  if ctx.machine then "State which result a command gives, and when" else "State which result `evaluate input` gives, and when"

/-- The reason to refuse the theorem `name`, if there is one. -/
private def Context.reason? (ctx : Context) (statement : Expr) (holds : Bool) : MetaM (Option String) := do
  forallTelescope statement fun vars body => do
    let parts ← ctx.parts (← Core.betaReduce (← zetaReduce body))
    let mut contents := #[]
    for part in parts do
      let content ← ctx.content (← mkForallFVars vars part) holds
      if content matches .something then return none
      contents := contents.push content
    let under := if ← vars.anyM isProof then " under its assumptions" else ""
    let said := "; ".intercalate (← (parts.zip contents).toList.mapM fun (part, content) => ctx.describe under part content)
    if contents.all (· matches .noModel) && !parts.any mentionsTwin then
      return some s!"missing model reference: {said}, and no assumption that is needed says something about it. {ctx.fixNoModel}"
    if contents.all (· matches .noModel | .hiddenState) && contents.any (· matches .hiddenState) then
      return some s!"missing model reference: {said}. {ctx.fixNoModel}"
    if contents.any (· matches .fixedInput | .someInput)
        && contents.all (· matches .noModel | .fixedInput | .someInput) then
      let fix := if contents.any (· matches .someInput) then fixSome else ctx.fixFixed
      return some s!"missing universal input parameter: {said}. {fix}"
    -- A refused theorem has work of its own left to tell which message is right.
    ctx.budget.set theoremLimit
    if let some text ← ctx.contradiction? vars then
      return some s!"contradictory hypothesis: {text}. {fixContradiction}"
    return some s!"tautological conclusion: {said}. {ctx.fixAny}"

/-- A statement with each proof in its conclusion that rests on the model turned into an assumption,
as for the index in `(evaluate input).items[0]`. -/
private def Context.withoutProofs (ctx : Context) (statement : Expr) : MetaM Expr :=
  forallTelescope statement fun vars body => do
    let found ← IO.mkRef #[]
    let visit (expr : Expr) : MetaM TransformStep := do
      unless ← isProof expr do return .continue
      let outer := (collectFVars {} expr).fvarIds.all fun id => vars.contains (.fvar id)
      if outer && !(← expr.getUsedConstants.allM ctx.declare) then
        found.modify fun found => if found.contains expr then found else found.push expr
      return .done expr
    discard <| Meta.transform body (pre := visit)
    let proofs ← found.get
    let types ← proofs.mapM inferType
    withLocalDeclsDND (types.mapIdx fun index type => (.mkSimple s!"proof{index}", type)) fun assumed => do
      let body := body.replace fun expr => (proofs.idxOf? expr).bind (assumed[·]?)
      mkForallFVars (vars ++ assumed) body

/-- Refuses the public theorem `name` when it says nothing about the model. -/
def Context.checkTheorem (ctx : Context) (name : Name) (type : Expr) : MetaM Unit := do
  let statement ← Core.betaReduce (← zetaReduce type)
  unless ctx.functions.any statement.getUsedConstants.contains do
    let env ← getEnv
    let hidden ← statement.getUsedConstants.filterM fun name => do
      pure ((env.find? name matches some (.defnInfo _)) && !name.isInternalDetail) <&&> ctx.dependsOnModel name
    let place := match hidden[0]? with
      | some name => s!" The definition `{name.replacePrefix ctx.model .anonymous}` hides it."
      | none => ""
    let applied := if ctx.machine then "a function of the model" else s!"`{ctx.evaluate}`"
    reject name s!"missing model reference: it never applies {applied} itself.{place} {ctx.fixNoModel} in the theorem itself"
    return
  ctx.budget.set theoremLimit
  let holds ← ctx.declare name
  let isDeclared (statement : Expr) := statement.getUsedConstants.allM ctx.declare
  let statement ← if ← isDeclared statement then pure statement else ctx.withoutProofs statement
  -- What is left out here is a statement that has no meaning for another model.
  unless ← isDeclared statement do return
  if let some reason ← ctx.reason? (← ctx.twin statement) holds then reject name reason

/-- Refuses the second of two rules with one statement: one of them is not stated. -/
def Context.checkRules (ctx : Context) (rules : Array Name) : MetaM Unit := do
  let mut seen : Array (Name × Expr) := #[]
  for name in rules do
    let some info := (← getEnv).find? name | throwError "the theorem {name} of a rule is not in the compiled module"
    let type ← Core.betaReduce (← zetaReduce info.type)
    let same (other : Expr) : MetaM Bool := attempt <| withReducible <| isDefEq type other
    match ← seen.findM? fun (_, other) => same other with
    | some (first, _) =>
      reject name s!"same statement as {first.replacePrefix ctx.model .anonymous}: each rule needs a theorem that states this rule. State what this rule promises, or remove the rule if it repeats the other"
    | none => seen := seen.push (name, type)

end Vacuity
