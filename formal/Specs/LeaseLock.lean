import Lean.Data.Json
import Specs.OracleWire

namespace Specs.LeaseLock

open Lean (FromJson ToJson)

inductive LeaseOpKind where
  | acquire
  | renew
  | release
  deriving Repr, DecidableEq, FromJson, ToJson

structure LeaseOp where
  op : LeaseOpKind
  clientId : Nat
  nowMs : Nat
  ttlMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive LeaseOutcome where
  | acquired
  | renewed
  | released
  | rejected
  deriving Repr, DecidableEq, FromJson, ToJson

structure LeaseState where
  held : Bool
  ownerId : Nat
  fenceToken : Nat
  expiresAtMs : Nat
  lastTimeMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure LeaseDecision where
  op : LeaseOpKind
  clientId : Nat
  outcome : LeaseOutcome
  held : Bool
  ownerId : Nat
  fenceToken : Nat
  expiresAtMs : Nat
  effectiveTimeMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  operations : List LeaseOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : LeaseState
  decisions : List LeaseDecision
  acquiredCount : Nat
  renewedCount : Nat
  releasedCount : Nat
  rejectedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def initState : LeaseState :=
  { held := false
    ownerId := 0
    fenceToken := 0
    expiresAtMs := 0
    lastTimeMs := 0 }

def normalizeState (st : LeaseState) (nowMs : Nat) : LeaseState :=
  let effNowMs := Nat.max st.lastTimeMs nowMs
  if st.held && st.expiresAtMs ≤ effNowMs then
    { held := false
      ownerId := 0
      fenceToken := st.fenceToken
      expiresAtMs := 0
      lastTimeMs := effNowMs }
  else
    { held := st.held
      ownerId := st.ownerId
      fenceToken := st.fenceToken
      expiresAtMs := st.expiresAtMs
      lastTimeMs := effNowMs }

def makeDecision (op : LeaseOp) (outcome : LeaseOutcome) (st : LeaseState) : LeaseDecision :=
  { op := op.op
    clientId := op.clientId
    outcome := outcome
    held := st.held
    ownerId := st.ownerId
    fenceToken := st.fenceToken
    expiresAtMs := st.expiresAtMs
    effectiveTimeMs := st.lastTimeMs }

def step (st : LeaseState) (op : LeaseOp) : LeaseState × LeaseDecision :=
  let base := normalizeState st op.nowMs
  let effNowMs := base.lastTimeMs
  let nextExpires := Nat.min OracleWire.maxSafeInt (effNowMs + op.ttlMs)
  match op.op with
  | LeaseOpKind.acquire =>
      if !base.held && effNowMs < nextExpires then
        let nextSt : LeaseState :=
          { held := true
            ownerId := op.clientId
            fenceToken := base.fenceToken + 1
            expiresAtMs := nextExpires
            lastTimeMs := effNowMs }
        (nextSt, makeDecision op LeaseOutcome.acquired nextSt)
      else
        (base, makeDecision op LeaseOutcome.rejected base)
  | LeaseOpKind.renew =>
      if base.held && base.ownerId == op.clientId && effNowMs < nextExpires then
        let nextSt : LeaseState :=
          { held := true
            ownerId := base.ownerId
            fenceToken := base.fenceToken
            expiresAtMs := nextExpires
            lastTimeMs := effNowMs }
        (nextSt, makeDecision op LeaseOutcome.renewed nextSt)
      else
        (base, makeDecision op LeaseOutcome.rejected base)
  | LeaseOpKind.release =>
      if base.held && base.ownerId == op.clientId then
        let nextSt : LeaseState :=
          { held := false
            ownerId := 0
            fenceToken := base.fenceToken
            expiresAtMs := 0
            lastTimeMs := effNowMs }
        (nextSt, makeDecision op LeaseOutcome.released nextSt)
      else
        (base, makeDecision op LeaseOutcome.rejected base)

def runSteps (st : LeaseState) : List LeaseOp → LeaseState × List LeaseDecision
  | [] => (st, [])
  | op :: rest =>
      let (st', dec) := step st op
      let (finalSt, decs) := runSteps st' rest
      (finalSt, dec :: decs)

def countOutcome (target : LeaseOutcome) (decs : List LeaseDecision) : Nat :=
  (decs.filter (fun d => decide (d.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, decs) := runSteps initState input.operations
  { finalState := finalSt
    decisions := decs
    acquiredCount := countOutcome LeaseOutcome.acquired decs
    renewedCount := countOutcome LeaseOutcome.renewed decs
    releasedCount := countOutcome LeaseOutcome.released decs
    rejectedCount := countOutcome LeaseOutcome.rejected decs }

private def checkSafeNatField (ctx : String) (field : String) (j : Lean.Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← Lean.fromJson? (α := Nat) val
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

private def validateOpJson (idx : Nat) (item : Lean.Json) : Except String Unit := do
  let ctx := s!"operations[{idx}]"
  OracleWire.checkExactKeys ctx ["op", "clientId", "nowMs", "ttlMs"] item
  OracleWire.requireStrField ctx "op" item
  let opJson ← OracleWire.getObjField ctx "op" item
  let _ ← Lean.fromJson? (α := LeaseOpKind) opJson
  checkSafeNatField ctx "clientId" item
  checkSafeNatField ctx "nowMs" item
  checkSafeNatField ctx "ttlMs" item

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["operations"] j
  let opsJson ← OracleWire.getObjField "payload" "operations" j
  let opElems ← OracleWire.getArrElems "operations" opsJson
  for (item, idx) in opElems.zipIdx do
    validateOpJson idx item
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate { operations := [] } =
      { finalState := initState
        decisions := []
        acquiredCount := 0
        renewedCount := 0
        releasedCount := 0
        rejectedCount := 0 } := by
  decide

example :
    evaluate
      { operations :=
          [ { op := LeaseOpKind.acquire, clientId := 1, nowMs := 100, ttlMs := 15 }
          , { op := LeaseOpKind.renew, clientId := 2, nowMs := 105, ttlMs := 10 }
          , { op := LeaseOpKind.renew, clientId := 1, nowMs := 108, ttlMs := 12 }
          , { op := LeaseOpKind.acquire, clientId := 3, nowMs := 119, ttlMs := 5 }
          , { op := LeaseOpKind.renew, clientId := 1, nowMs := 120, ttlMs := 10 }
          , { op := LeaseOpKind.acquire, clientId := 3, nowMs := 120, ttlMs := 7 }
          , { op := LeaseOpKind.release, clientId := 3, nowMs := 123, ttlMs := 0 } ] } =
      { finalState :=
          { held := false, ownerId := 0, fenceToken := 2, expiresAtMs := 0, lastTimeMs := 123 }
        decisions :=
          [ { op := LeaseOpKind.acquire, clientId := 1, outcome := LeaseOutcome.acquired, held := true, ownerId := 1, fenceToken := 1, expiresAtMs := 115, effectiveTimeMs := 100 }
          , { op := LeaseOpKind.renew, clientId := 2, outcome := LeaseOutcome.rejected, held := true, ownerId := 1, fenceToken := 1, expiresAtMs := 115, effectiveTimeMs := 105 }
          , { op := LeaseOpKind.renew, clientId := 1, outcome := LeaseOutcome.renewed, held := true, ownerId := 1, fenceToken := 1, expiresAtMs := 120, effectiveTimeMs := 108 }
          , { op := LeaseOpKind.acquire, clientId := 3, outcome := LeaseOutcome.rejected, held := true, ownerId := 1, fenceToken := 1, expiresAtMs := 120, effectiveTimeMs := 119 }
          , { op := LeaseOpKind.renew, clientId := 1, outcome := LeaseOutcome.rejected, held := false, ownerId := 0, fenceToken := 1, expiresAtMs := 0, effectiveTimeMs := 120 }
          , { op := LeaseOpKind.acquire, clientId := 3, outcome := LeaseOutcome.acquired, held := true, ownerId := 3, fenceToken := 2, expiresAtMs := 127, effectiveTimeMs := 120 }
          , { op := LeaseOpKind.release, clientId := 3, outcome := LeaseOutcome.released, held := false, ownerId := 0, fenceToken := 2, expiresAtMs := 0, effectiveTimeMs := 123 } ]
        acquiredCount := 2
        renewedCount := 1
        releasedCount := 1
        rejectedCount := 3 } := by
  decide

example :
    evaluate
      { operations :=
          [ { op := LeaseOpKind.acquire, clientId := 0, nowMs := 50, ttlMs := 0 }
          , { op := LeaseOpKind.acquire, clientId := 0, nowMs := 50, ttlMs := 20 }
          , { op := LeaseOpKind.release, clientId := 1, nowMs := 40, ttlMs := 0 }
          , { op := LeaseOpKind.renew, clientId := 0, nowMs := 30, ttlMs := 25 }
          , { op := LeaseOpKind.release, clientId := 0, nowMs := 75, ttlMs := 0 } ] } =
      { finalState :=
          { held := false, ownerId := 0, fenceToken := 1, expiresAtMs := 0, lastTimeMs := 75 }
        decisions :=
          [ { op := LeaseOpKind.acquire, clientId := 0, outcome := LeaseOutcome.rejected, held := false, ownerId := 0, fenceToken := 0, expiresAtMs := 0, effectiveTimeMs := 50 }
          , { op := LeaseOpKind.acquire, clientId := 0, outcome := LeaseOutcome.acquired, held := true, ownerId := 0, fenceToken := 1, expiresAtMs := 70, effectiveTimeMs := 50 }
          , { op := LeaseOpKind.release, clientId := 1, outcome := LeaseOutcome.rejected, held := true, ownerId := 0, fenceToken := 1, expiresAtMs := 70, effectiveTimeMs := 50 }
          , { op := LeaseOpKind.renew, clientId := 0, outcome := LeaseOutcome.renewed, held := true, ownerId := 0, fenceToken := 1, expiresAtMs := 75, effectiveTimeMs := 50 }
          , { op := LeaseOpKind.release, clientId := 0, outcome := LeaseOutcome.rejected, held := false, ownerId := 0, fenceToken := 1, expiresAtMs := 0, effectiveTimeMs := 75 } ]
        acquiredCount := 1
        renewedCount := 1
        releasedCount := 0
        rejectedCount := 3 } := by
  decide

example :
    evaluate
      { operations :=
          [ { op := LeaseOpKind.acquire, clientId := 9007199254740991, nowMs := 9007199254740990, ttlMs := 9007199254740991 }
          , { op := LeaseOpKind.acquire, clientId := 2, nowMs := 9007199254740991, ttlMs := 10 } ] } =
      { finalState :=
          { held := false, ownerId := 0, fenceToken := 1, expiresAtMs := 0, lastTimeMs := 9007199254740991 }
        decisions :=
          [ { op := LeaseOpKind.acquire, clientId := 9007199254740991, outcome := LeaseOutcome.acquired, held := true, ownerId := 9007199254740991, fenceToken := 1, expiresAtMs := 9007199254740991, effectiveTimeMs := 9007199254740990 }
          , { op := LeaseOpKind.acquire, clientId := 2, outcome := LeaseOutcome.rejected, held := false, ownerId := 0, fenceToken := 1, expiresAtMs := 0, effectiveTimeMs := 9007199254740991 } ]
        acquiredCount := 1
        renewedCount := 0
        releasedCount := 0
        rejectedCount := 1 } := by
  simp [evaluate, runSteps, step, normalizeState, makeDecision, countOutcome, initState, OracleWire.maxSafeInt]

private def StateWellFormed (st : LeaseState) : Prop :=
  (st.held = false → st.ownerId = 0 ∧ st.expiresAtMs = 0) ∧
    (st.held = true → st.lastTimeMs < st.expiresAtMs)

private theorem normalizeState_time (st : LeaseState) (nowMs : Nat) :
    (normalizeState st nowMs).lastTimeMs = Nat.max st.lastTimeMs nowMs := by
  by_cases h : st.held && st.expiresAtMs ≤ Nat.max st.lastTimeMs nowMs <;>
    simp [normalizeState, h]

private theorem normalizeState_fence (st : LeaseState) (nowMs : Nat) :
    (normalizeState st nowMs).fenceToken = st.fenceToken := by
  by_cases h : st.held && st.expiresAtMs ≤ Nat.max st.lastTimeMs nowMs <;>
    simp [normalizeState, h]

private theorem normalizeState_props (st : LeaseState) (nowMs : Nat) (hwf : StateWellFormed st) :
    let base := normalizeState st nowMs
    base.lastTimeMs = Nat.max st.lastTimeMs nowMs ∧
      base.fenceToken = st.fenceToken ∧
      StateWellFormed base := by
  by_cases h : st.held && st.expiresAtMs ≤ Nat.max st.lastTimeMs nowMs
  · simp only [normalizeState, h, ↓reduceIte, StateWellFormed]
    exact ⟨trivial, trivial, fun _ => ⟨trivial, trivial⟩, fun hf => absurd hf Bool.noConfusion⟩
  · simp only [normalizeState, h, Bool.false_eq_true, ↓reduceIte, StateWellFormed]
    refine ⟨trivial, trivial, hwf.1, ?_⟩
    intro htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_le] at h
    exact h htrue

private theorem step_wellFormed (st : LeaseState) (op : LeaseOp) (hwf : StateWellFormed st) :
    StateWellFormed (step st op).1 := by
  have ⟨_, _, hbase⟩ := normalizeState_props st op.nowMs hwf
  unfold step
  dsimp only
  cases op.op <;> dsimp only
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      exact ⟨fun h => absurd h Bool.noConfusion, fun _ => hcond.2⟩
    · exact hbase
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      exact ⟨fun h => absurd h Bool.noConfusion, fun _ => hcond.2⟩
    · exact hbase
  · split
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h Bool.noConfusion⟩
    · exact hbase

private theorem runSteps_wellFormed (st : LeaseState) (ops : List LeaseOp)
    (hwf : StateWellFormed st) :
    StateWellFormed (runSteps st ops).1 := by
  induction ops generalizing st with
  | nil => exact hwf
  | cons op rest ih =>
    simpa [runSteps] using ih (step st op).1 (step_wellFormed st op hwf)

private theorem countOutcome_sum (decs : List LeaseDecision) :
    countOutcome LeaseOutcome.acquired decs + countOutcome LeaseOutcome.renewed decs +
        countOutcome LeaseOutcome.released decs + countOutcome LeaseOutcome.rejected decs =
      decs.length := by
  induction decs with
  | nil => rfl
  | cons d ds ih =>
    cases h : d.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

private theorem step_fence_delta (st : LeaseState) (op : LeaseOp) :
    (step st op).1.fenceToken =
      st.fenceToken + if (step st op).2.outcome = LeaseOutcome.acquired then 1 else 0 := by
  have hnorm := normalizeState_fence st op.nowMs
  unfold step
  dsimp only
  cases op.op <;> dsimp only <;> split <;> simp [makeDecision, hnorm]

private theorem runSteps_fence_eq (st : LeaseState) (ops : List LeaseOp) :
    (runSteps st ops).1.fenceToken =
      st.fenceToken + countOutcome LeaseOutcome.acquired (runSteps st ops).2 ∧
      (runSteps st ops).2.length = ops.length := by
  induction ops generalizing st with
  | nil => simp [runSteps, countOutcome]
  | cons op rest ih =>
    have hstep := step_fence_delta st op
    have hrest := ih (step st op).1
    simp only [runSteps]
    constructor
    · rw [hrest.1, hstep]
      cases h : (step st op).2.outcome <;> simp [countOutcome, h] <;> omega
    · simp [hrest.2]

theorem initState_eq :
    initState =
      { held := false
        ownerId := 0
        fenceToken := 0
        expiresAtMs := 0
        lastTimeMs := 0 } :=
  rfl

theorem step_clock_monotonic (st : LeaseState) (op : LeaseOp) :
    st.lastTimeMs ≤ (step st op).1.lastTimeMs ∧
      (step st op).2.effectiveTimeMs = (step st op).1.lastTimeMs := by
  have hnorm_time := normalizeState_time st op.nowMs
  unfold step
  dsimp only
  cases op.op <;> dsimp only <;> split <;> simp [makeDecision, hnorm_time, Nat.le_max_left]

theorem step_fence_monotonic (st : LeaseState) (op : LeaseOp) :
    st.fenceToken ≤ (step st op).1.fenceToken := by
  rw [step_fence_delta st op]
  exact Nat.le_add_right _ _

theorem step_acquire_strict_fence (st : LeaseState) (op : LeaseOp)
    (hop : op.op = LeaseOpKind.acquire)
    (hfree : st.held = false ∨ st.expiresAtMs ≤ Nat.max st.lastTimeMs op.nowMs)
    (hwin : Nat.max st.lastTimeMs op.nowMs < Nat.min OracleWire.maxSafeInt (Nat.max st.lastTimeMs op.nowMs + op.ttlMs)) :
    (step st op).2.outcome = LeaseOutcome.acquired ∧
      (step st op).1.fenceToken = st.fenceToken + 1 ∧
      st.fenceToken < (step st op).1.fenceToken ∧
      (step st op).1.held = true ∧
      (step st op).1.ownerId = op.clientId := by
  have hbase_free : (normalizeState st op.nowMs).held = false := by
    unfold normalizeState
    rcases hfree with hheld | hexp
    · simp [hheld]
    · by_cases hheld : st.held
      · simp [hheld, hexp]
      · simp [hheld]
  have hbase_time := normalizeState_time st op.nowMs
  have hbase_fence := normalizeState_fence st op.nowMs
  unfold step
  simp only [hop, hbase_time]
  have hcond : (!((normalizeState st op.nowMs).held) &&
      decide (Nat.max st.lastTimeMs op.nowMs <
        Nat.min OracleWire.maxSafeInt (Nat.max st.lastTimeMs op.nowMs + op.ttlMs))) = true := by
    simp [hbase_free, hwin]
  simp [hcond, makeDecision, hbase_fence]

theorem step_acquire_while_held_rejected (st : LeaseState) (op : LeaseOp)
    (hop : op.op = LeaseOpKind.acquire)
    (hheld : st.held = true)
    (hactive : Nat.max st.lastTimeMs op.nowMs < st.expiresAtMs) :
    (step st op).2.outcome = LeaseOutcome.rejected ∧
      (step st op).1.held = true ∧
      (step st op).1.ownerId = st.ownerId ∧
      (step st op).1.fenceToken = st.fenceToken ∧
      (step st op).1.expiresAtMs = st.expiresAtMs := by
  have hnotle : ¬ st.expiresAtMs ≤ Nat.max st.lastTimeMs op.nowMs := Nat.not_le_of_gt hactive
  have hbase : normalizeState st op.nowMs =
      { held := true
        ownerId := st.ownerId
        fenceToken := st.fenceToken
        expiresAtMs := st.expiresAtMs
        lastTimeMs := Nat.max st.lastTimeMs op.nowMs } := by
    simp [normalizeState, hheld, hnotle]
  unfold step
  simp [hop, hbase, makeDecision]

theorem step_renew_expired_rejected (st : LeaseState) (op : LeaseOp)
    (hop : op.op = LeaseOpKind.renew)
    (hexp : st.held = false ∨ st.expiresAtMs ≤ Nat.max st.lastTimeMs op.nowMs) :
    (step st op).2.outcome = LeaseOutcome.rejected ∧
      (step st op).1.held = false ∧
      (step st op).1.fenceToken = st.fenceToken := by
  have hbase_free : (normalizeState st op.nowMs).held = false := by
    unfold normalizeState
    rcases hexp with hheld | hle
    · simp [hheld]
    · by_cases hheld : st.held
      · simp [hheld, hle]
      · simp [hheld]
  have hbase_fence := normalizeState_fence st op.nowMs
  unfold step
  simp [hop, hbase_free, makeDecision, hbase_fence]

theorem step_renew_non_owner_rejected (st : LeaseState) (op : LeaseOp)
    (hop : op.op = LeaseOpKind.renew)
    (hheld : st.held = true)
    (hactive : Nat.max st.lastTimeMs op.nowMs < st.expiresAtMs)
    (hne : op.clientId ≠ st.ownerId) :
    (step st op).2.outcome = LeaseOutcome.rejected ∧
      (step st op).1.held = true ∧
      (step st op).1.ownerId = st.ownerId ∧
      (step st op).1.fenceToken = st.fenceToken ∧
      (step st op).1.expiresAtMs = st.expiresAtMs := by
  have hnotle : ¬ st.expiresAtMs ≤ Nat.max st.lastTimeMs op.nowMs := Nat.not_le_of_gt hactive
  have hbase : normalizeState st op.nowMs =
      { held := true
        ownerId := st.ownerId
        fenceToken := st.fenceToken
        expiresAtMs := st.expiresAtMs
        lastTimeMs := Nat.max st.lastTimeMs op.nowMs } := by
    simp [normalizeState, hheld, hnotle]
  have hbeq : (st.ownerId == op.clientId) = false := beq_false_of_ne (Ne.symm hne)
  unfold step
  simp [hop, hbase, hbeq, makeDecision]

theorem step_renew_owner_preserves_fence (st : LeaseState) (op : LeaseOp)
    (hop : op.op = LeaseOpKind.renew)
    (hheld : st.held = true)
    (hactive : Nat.max st.lastTimeMs op.nowMs < st.expiresAtMs)
    (howner : op.clientId = st.ownerId)
    (hwin : Nat.max st.lastTimeMs op.nowMs < Nat.min OracleWire.maxSafeInt (Nat.max st.lastTimeMs op.nowMs + op.ttlMs)) :
    (step st op).2.outcome = LeaseOutcome.renewed ∧
      (step st op).1.held = true ∧
      (step st op).1.ownerId = st.ownerId ∧
      (step st op).1.fenceToken = st.fenceToken ∧
      (step st op).1.expiresAtMs =
        Nat.min OracleWire.maxSafeInt (Nat.max st.lastTimeMs op.nowMs + op.ttlMs) := by
  have hnotle : ¬ st.expiresAtMs ≤ Nat.max st.lastTimeMs op.nowMs := Nat.not_le_of_gt hactive
  have hbase : normalizeState st op.nowMs =
      { held := true
        ownerId := st.ownerId
        fenceToken := st.fenceToken
        expiresAtMs := st.expiresAtMs
        lastTimeMs := Nat.max st.lastTimeMs op.nowMs } := by
    simp [normalizeState, hheld, hnotle]
  unfold step
  simp [hop, hbase, howner, hwin, makeDecision]

theorem step_release_owner_frees (st : LeaseState) (op : LeaseOp)
    (hop : op.op = LeaseOpKind.release)
    (hheld : st.held = true)
    (hactive : Nat.max st.lastTimeMs op.nowMs < st.expiresAtMs)
    (howner : op.clientId = st.ownerId) :
    (step st op).2.outcome = LeaseOutcome.released ∧
      (step st op).1.held = false ∧
      (step st op).1.ownerId = 0 ∧
      (step st op).1.expiresAtMs = 0 ∧
      (step st op).1.fenceToken = st.fenceToken := by
  have hnotle : ¬ st.expiresAtMs ≤ Nat.max st.lastTimeMs op.nowMs := Nat.not_le_of_gt hactive
  have hbase : normalizeState st op.nowMs =
      { held := true
        ownerId := st.ownerId
        fenceToken := st.fenceToken
        expiresAtMs := st.expiresAtMs
        lastTimeMs := Nat.max st.lastTimeMs op.nowMs } := by
    simp [normalizeState, hheld, hnotle]
  unfold step
  simp [hop, hbase, howner, makeDecision]

theorem step_decision_matches_state (st : LeaseState) (op : LeaseOp) :
    (step st op).2.held = (step st op).1.held ∧
      (step st op).2.ownerId = (step st op).1.ownerId ∧
      (step st op).2.fenceToken = (step st op).1.fenceToken ∧
      (step st op).2.expiresAtMs = (step st op).1.expiresAtMs ∧
      (step st op).2.effectiveTimeMs = (step st op).1.lastTimeMs := by
  unfold step
  dsimp only
  cases op.op <;> dsimp only <;> split <;> simp [makeDecision]

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).decisions.length = input.operations.length ∧
      (evaluate input).acquiredCount + (evaluate input).renewedCount +
          (evaluate input).releasedCount + (evaluate input).rejectedCount =
        input.operations.length := by
  have hrun := runSteps_fence_eq initState input.operations
  refine ⟨?_, ?_⟩
  · simpa [evaluate] using hrun.2
  · simp only [evaluate]
    rw [countOutcome_sum, hrun.2]

theorem evaluate_fence_eq_acquiredCount (input : SpecInput) :
    (evaluate input).finalState.fenceToken = (evaluate input).acquiredCount := by
  have hrun := runSteps_fence_eq initState input.operations
  simpa [evaluate, initState] using hrun.1

theorem evaluate_free_canonical (input : SpecInput)
    (hfree : (evaluate input).finalState.held = false) :
    (evaluate input).finalState.ownerId = 0 ∧
      (evaluate input).finalState.expiresAtMs = 0 := by
  have hwf_init : StateWellFormed initState :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h Bool.noConfusion⟩
  have hwf_final := runSteps_wellFormed initState input.operations hwf_init
  exact hwf_final.1 hfree

theorem evaluate_held_positive_window (input : SpecInput)
    (hheld : (evaluate input).finalState.held = true) :
    (evaluate input).finalState.lastTimeMs < (evaluate input).finalState.expiresAtMs := by
  have hwf_init : StateWellFormed initState :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h Bool.noConfusion⟩
  have hwf_final := runSteps_wellFormed initState input.operations hwf_init
  exact hwf_final.2 hheld

end Specs.LeaseLock
