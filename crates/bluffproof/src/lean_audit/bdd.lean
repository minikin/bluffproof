open Lean Meta Elab in
private def tacticCloses (goal : MVarId) (tactic : Syntax) : MetaM Bool :=
  withoutModifyingState do
    try
      let remaining ← Term.TermElabM.run' <| Term.withoutErrToSorry <|
        Tactic.run goal (Tactic.withoutRecover (Tactic.evalTactic tactic))
      unless remaining.isEmpty && (← goal.isAssigned) do return false
      goal.withContext do
        let proof ← instantiateMVars (mkMVar goal)
        -- Tactic evaluation can still close a goal with a synthetic sorry after an error.
        if proof.hasSorry || proof.hasMVar then return false
        match Kernel.check (← getEnv) (← getLCtx) proof with
        | .ok proofType => isDefEq proofType (← goal.getType)
        | .error _ => return false
    catch _ =>
      return false

open Lean in
private def isEvaluateConst (model name : Name) : Bool :=
  let userName := privateToUserName name
  userName == model ++ `evaluate || userName == model ++ `evalWireJson

open Lean Meta in
private def modelHelpers (model : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? model | return #[]
  env.header.moduleData[idx.toNat]!.constNames.filterM fun name => do
    let userName := privateToUserName name
    if !model.isPrefixOf userName || isEvaluateConst model name || userName.isInternalDetail
        || env.isProjectionFn name || isInstanceCore env name then
      return false
    let some (.defnInfo info) := env.find? name | return false
    return !(← isRecursiveDefinition name) && !info.value.getUsedConstants.contains name

open Lean in
private partial def collectMaximal (select : Expr → Bool) (expr : Expr)
    (found : Array Expr := #[]) : Array Expr :=
  if select expr then
    if found.contains expr then found else found.push expr
  else
    match expr with
    | .app .. => expr.getAppArgs.foldl (fun acc arg => collectMaximal select arg acc)
        (collectMaximal select expr.getAppFn found)
    | .lam _ type body _ | .forallE _ type body _ =>
        collectMaximal select body (collectMaximal select type found)
    | .letE _ type value body _ =>
        collectMaximal select body (collectMaximal select value (collectMaximal select type found))
    | .mdata _ inner | .proj _ _ inner => collectMaximal select inner found
    | _ => found

open Lean Meta in
private def generalizeInContext (goal : MVarId) (terms : Array Expr) :
    MetaM (Array FVarId × MVarId) := goal.withContext do
  if terms.isEmpty then return (#[], goal)
  let lctx ← getLCtx
  let hypotheses := lctx.getFVarIds.filter fun id => !(lctx.get! id).isImplementationDetail
  let terms := terms.qsort fun lhs rhs => lhs.approxDepth < rhs.approxDepth
  let (_, locals, goal) ← goal.generalizeHyp (terms.map fun expr => { expr }) hypotheses
  return (locals, goal)

open Lean in
private def rootedInGeneralized (env : Environment) (locals : Array FVarId) : Expr → Bool
  | .fvar id => locals.contains id
  | .proj _ _ obj | .mdata _ obj => rootedInGeneralized env locals obj
  | expr@(.app _ obj) =>
      expr.getAppFn.constName?.any env.isProjectionFn && rootedInGeneralized env locals obj
  | _ => false

open Lean Meta in
private def isOptionType (type : Expr) : MetaM Bool :=
  return (← whnfR type).isAppOfArity ``Option 1

open Lean Meta Elab in
/-- Closes `goal` by cases on at most three values that `splits` accepts the type of: variables in
`locals`, and fields of them. -/
private def closesBySplitting (goal : MVarId) (locals : Array FVarId)
    (splits : Expr → MetaM Bool) : MetaM Bool :=
  goal.withContext do
    let env ← getEnv
    let fromGeneralized := rootedInGeneralized env locals
    let target ← goal.getType
    let mut variables := #[]
    let mut projections := #[]
    let lctx ← getLCtx
    let candidates := lctx.getFVarIds.foldl (fun acc id =>
      collectMaximal fromGeneralized (lctx.get! id).type acc) (collectMaximal fromGeneralized target)
    for expr in candidates do
      if !expr.hasLooseBVars && (← splits (← inferType expr)) then
        if let .fvar id := expr then
          variables := variables.push id
        else
          projections := projections.push expr
    let selected := projections.extract 0 (3 - variables.size)
    if variables.isEmpty && selected.isEmpty then return false
    let (generalized, splitGoal) ← generalizeInContext goal selected
    splitGoal.withContext do
      let mut split ← `(tactic| first | (simp_all; done) | (omega; done) | (decide; done))
      for id in (variables ++ generalized).extract 0 3 |>.reverse do
        let ident := mkIdent (← id.getUserName)
        let target ← `(Parser.Tactic.elimTarget| $ident:ident)
        split ← `(tactic| cases $target <;> $split:tactic)
      tacticCloses splitGoal split

open Lean Meta Elab in
private def solveGeneralized (locals : Array FVarId) (body : Expr) : MetaM Bool := do
  let goal := (← mkFreshExprSyntheticOpaqueMVar body).mvarId!
  let solve ← `(tactic| first | (rfl; done) | (trivial; done) | (decide; done) | (omega; done) | (simp_all; done))
  if ← tacticCloses goal solve then
    return true
  closesBySplitting goal locals fun type => do
    return (← isDefEq type (mkConst ``Bool)) || (← isOptionType type)

open Lean Meta in
private def modelIndependent (model : Name) (isModel : Expr → Bool) (hyps : Array Expr)
    (body : Expr) : MetaM Bool := do
  let calls := hyps.foldl (fun acc hyp => collectMaximal isModel hyp acc) (collectMaximal isModel body)
  let original ← mkFreshExprSyntheticOpaqueMVar body
  let (locals, goal) ← generalizeInContext original.mvarId! calls
  let helpers ← modelHelpers model
  goal.withContext do
    let params := (← getLCtx).getFVarIds
    let type ← mkForallFVars (params.map mkFVar) (← goal.getType)
    let expanded ← deltaExpand type helpers.contains
    withLCtx {} #[] do
      forallTelescope expanded fun vars target => do
        let fresh := (params.zip vars).filterMap fun (old, var) =>
          if locals.contains old then some var.fvarId! else none
        solveGeneralized fresh target

open Lean Meta in
private def auditBddTheorem (model : Name) (name : Name) (type : Expr) : MetaM Unit := do
  withCanUnfoldPred (fun cfg info =>
    if isEvaluateConst model info.name then pure false else canUnfoldDefault cfg info) do
    forallTelescopeReducing type fun fvars body => do
      let body ← Core.betaReduce (← zetaReduce body)
      let hyps ← fvars.mapM fun hyp => do Core.betaReduce (← zetaReduce (← inferType hyp))
      let valueFVars ← fvars.filterM fun var => do return !(← isProp (← inferType var))
      let statements := hyps.push body
      let isModel := fun (expr : Expr) => expr.getAppFn.constName?.any (isEvaluateConst model)
      if !statements.any (fun expr => expr.getUsedConstants.any (isEvaluateConst model)) then
        IO.println s!"VACUOUS_THM:{name}:missing model reference"
      else if !statements.any (fun statement => (statement.find? fun expr => expr.isApp && isModel expr
          && expr.getAppArgs.any fun arg => valueFVars.any fun var => arg.containsFVar var.fvarId!).isSome) then
        IO.println s!"VACUOUS_THM:{name}:missing universal input parameter"
      else
        let falseGoal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
        let contradict ← `(tactic| first | (contradiction; done) | (trivial; done) | (omega; done) | (simp_all; done))
        if (← tacticCloses falseGoal.mvarId! contradict)
            || (← closesBySplitting falseGoal.mvarId! (valueFVars.map (·.fvarId!)) isOptionType) then
          IO.println s!"VACUOUS_THM:{name}:contradictory hypothesis"
        else if ← modelIndependent model (fun expr => !expr.hasLooseBVars && isModel expr) hyps body then
          IO.println s!"VACUOUS_THM:{name}:tautological conclusion"

open Lean Meta in
private def wireDeclarationRange (name : Name) : MetaM (Option DeclarationRanges) := do
  for candidate in [name, name.getPrefix, name.getPrefix.getPrefix] do
    if let some ranges ← findDeclarationRanges? candidate then
      return some ranges
  return none

open Lean Meta in
private def auditBddWire (model : Name) (typesStart typesEnd : Nat) : MetaM Unit := do
  let env ← getEnv
  let wire := model ++ `evalWireJson
  let evaluate := model ++ `evaluate
  let some (.defnInfo wireInfo) := env.find? wire
    | IO.println s!"INVALID_WIRE:{model}:missing evalWireJson definition"
  let mut pending := wireInfo.value.getUsedConstants
  unless pending.contains evaluate do
    IO.println s!"INVALID_WIRE:{model}:evalWireJson does not reference {evaluate}"
    return
  let mut seen : Std.HashSet Name := {}
  while let some name := pending.back? do
    pending := pending.pop
    if name == evaluate || name == wire || seen.contains name then
      continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if (`Init).isPrefixOf owner || (`Std).isPrefixOf owner || (`Lean).isPrefixOf owner
        || owner == `Specs.OracleWire then
      continue
    let userName := privateToUserName name
    if owner != model then
      IO.println s!"INVALID_WIRE:{model}:evalWireJson uses external declaration {userName}"
      return
    let ranges ← wireDeclarationRange name
    unless ranges.any (fun ranges =>
        typesStart ≤ ranges.range.pos.line && ranges.range.pos.line ≤ typesEnd) do
      IO.println s!"INVALID_WIRE:{model}:evalWireJson uses handwritten declaration {userName}"
      return
    match env.find? name with
    | some (.defnInfo info) => pending := pending ++ info.value.getUsedConstants
    | some (.thmInfo info) => pending := pending ++ info.value.getUsedConstants
    | _ => pure ()
