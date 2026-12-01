import Lean.Data.Json
import Specs.OracleWire

namespace Specs.LeakyBucket

open Lean (FromJson ToJson)

structure Config where
  capacity : Nat
  leakPerMs : Nat
  initialTimeMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure Op where
  id : Nat
  timestampMs : Nat
  amount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Outcome where
  | accepted
  | overflow
  deriving Repr, DecidableEq, FromJson, ToJson

structure BucketState where
  queue : Nat
  lastLeakMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure Decision where
  id : Nat
  outcome : Outcome
  queueAfter : Nat
  effectiveTimeMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  config : Config
  ops : List Op
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : BucketState
  decisions : List Decision
  acceptedCount : Nat
  overflowCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def initState (cfg : Config) : BucketState :=
  { queue := 0
    lastLeakMs := cfg.initialTimeMs }

def drain (cfg : Config) (st : BucketState) (nowMs : Nat) : Nat × Nat :=
  if nowMs ≤ st.lastLeakMs then
    (st.queue, st.lastLeakMs)
  else
    let elapsed := nowMs - st.lastLeakMs
    let leaked := elapsed * cfg.leakPerMs
    (st.queue - leaked, nowMs)

def step (cfg : Config) (st : BucketState) (op : Op) : BucketState × Decision :=
  let (drained, effTime) := drain cfg st op.timestampMs
  if drained + op.amount ≤ cfg.capacity then
    let nextQueue := drained + op.amount
    ( { queue := nextQueue
        lastLeakMs := effTime }
    , { id := op.id
        outcome := Outcome.accepted
        queueAfter := nextQueue
        effectiveTimeMs := effTime } )
  else
    ( { queue := drained
        lastLeakMs := effTime }
    , { id := op.id
        outcome := Outcome.overflow
        queueAfter := drained
        effectiveTimeMs := effTime } )

def runSteps (cfg : Config) (st : BucketState) : List Op → BucketState × List Decision
  | [] => (st, [])
  | op :: rest =>
      let (st', dec) := step cfg st op
      let (finalSt, decs) := runSteps cfg st' rest
      (finalSt, dec :: decs)

def countOutcome (target : Outcome) (decs : List Decision) : Nat :=
  (decs.filter (fun d => decide (d.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, decs) := runSteps input.config (initState input.config) input.ops
  { finalState := finalSt
    decisions := decs
    acceptedCount := countOutcome Outcome.accepted decs
    overflowCount := countOutcome Outcome.overflow decs }

private def validateKeys (j : Lean.Json) : Except String Unit := do
  OracleWire.checkExactKeys "payload" ["config", "ops"] j
  let cfgJson ← OracleWire.getObjField "payload" "config" j
  OracleWire.checkExactKeys "config" ["capacity", "leakPerMs", "initialTimeMs"] cfgJson
  let opsJson ← OracleWire.getObjField "payload" "ops" j
  let opElems ← OracleWire.getArrElems "ops" opsJson
  for (item, idx) in opElems.zipIdx do
    OracleWire.checkExactKeys s!"ops[{idx}]" ["id", "timestampMs", "amount"] item

private def validateInput (input : SpecInput) : Except String Unit := do
  OracleWire.checkSafeNat "config.capacity" input.config.capacity
  OracleWire.checkSafeNat "config.leakPerMs" input.config.leakPerMs
  OracleWire.checkSafeNat "config.initialTimeMs" input.config.initialTimeMs
  for op in input.ops do
    OracleWire.checkSafeNat "op.id" op.id
    OracleWire.checkSafeNat "op.timestampMs" op.timestampMs
    OracleWire.checkSafeNat "op.amount" op.amount

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  validateKeys j
  let input ← Lean.fromJson? (α := SpecInput) j
  validateInput input
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { config := { capacity := 10, leakPerMs := 3, initialTimeMs := 100 }
        ops :=
          [ { id := 1, timestampMs := 100, amount := 7 }
          , { id := 2, timestampMs := 102, amount := 5 }
          , { id := 3, timestampMs := 102, amount := 6 }
          , { id := 4, timestampMs := 95, amount := 3 } ] } =
      { finalState := { queue := 9, lastLeakMs := 102 }
        decisions :=
          [ { id := 1, outcome := Outcome.accepted, queueAfter := 7, effectiveTimeMs := 100 }
          , { id := 2, outcome := Outcome.accepted, queueAfter := 6, effectiveTimeMs := 102 }
          , { id := 3, outcome := Outcome.overflow, queueAfter := 6, effectiveTimeMs := 102 }
          , { id := 4, outcome := Outcome.accepted, queueAfter := 9, effectiveTimeMs := 102 } ]
        acceptedCount := 3
        overflowCount := 1 } := by
  decide

example :
    evaluate
      { config := { capacity := 0, leakPerMs := 9007199254740991, initialTimeMs := 10 }
        ops :=
          [ { id := 1, timestampMs := 9007199254740991, amount := 0 }
          , { id := 2, timestampMs := 9007199254740991, amount := 1 } ] } =
      { finalState := { queue := 0, lastLeakMs := 9007199254740991 }
        decisions :=
          [ { id := 1, outcome := Outcome.accepted, queueAfter := 0, effectiveTimeMs := 9007199254740991 }
          , { id := 2, outcome := Outcome.overflow, queueAfter := 0, effectiveTimeMs := 9007199254740991 } ]
        acceptedCount := 1
        overflowCount := 1 } := by
  decide

example :
    evaluate
      { config := { capacity := 15, leakPerMs := 4, initialTimeMs := 50 }
        ops :=
          [ { id := 10, timestampMs := 51, amount := 11 }
          , { id := 11, timestampMs := 56, amount := 5 }
          , { id := 12, timestampMs := 58, amount := 16 } ] } =
      { finalState := { queue := 0, lastLeakMs := 58 }
        decisions :=
          [ { id := 10, outcome := Outcome.accepted, queueAfter := 11, effectiveTimeMs := 51 }
          , { id := 11, outcome := Outcome.accepted, queueAfter := 5, effectiveTimeMs := 56 }
          , { id := 12, outcome := Outcome.overflow, queueAfter := 0, effectiveTimeMs := 58 } ]
        acceptedCount := 2
        overflowCount := 1 } := by
  decide

private theorem drain_le_queue (cfg : Config) (st : BucketState) (nowMs : Nat) :
    (drain cfg st nowMs).1 ≤ st.queue := by
  unfold drain
  split
  · exact Nat.le_refl _
  · exact Nat.sub_le _ _

private theorem step_queue_le_capacity (cfg : Config) (st : BucketState) (op : Op)
    (hst : st.queue ≤ cfg.capacity) :
    (step cfg st op).1.queue ≤ cfg.capacity := by
  unfold step
  have hdrain := drain_le_queue cfg st op.timestampMs
  dsimp only
  split <;> dsimp only <;> omega

private theorem runSteps_queue_le_capacity (cfg : Config) (st : BucketState) (ops : List Op)
    (hst : st.queue ≤ cfg.capacity) :
    (runSteps cfg st ops).1.queue ≤ cfg.capacity := by
  induction ops generalizing st with
  | nil => exact hst
  | cons op rest ih =>
      simpa [runSteps] using ih (step cfg st op).1 (step_queue_le_capacity cfg st op hst)

private theorem step_id (cfg : Config) (st : BucketState) (op : Op) :
    (step cfg st op).2.id = op.id := by
  unfold step
  dsimp only
  split <;> rfl

private theorem runSteps_map_id (cfg : Config) (st : BucketState) (ops : List Op) :
    (runSteps cfg st ops).2.map Decision.id = ops.map Op.id := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
      simp [runSteps, step_id, ih]

private theorem countOutcome_sum (decs : List Decision) :
    countOutcome Outcome.accepted decs + countOutcome Outcome.overflow decs = decs.length := by
  induction decs with
  | nil => rfl
  | cons d ds ih =>
      cases h : d.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

theorem initState_eq (cfg : Config) :
    initState cfg = { queue := 0, lastLeakMs := cfg.initialTimeMs } :=
  rfl

theorem drain_skew (cfg : Config) (st : BucketState) (nowMs : Nat)
    (hskew : nowMs ≤ st.lastLeakMs) :
    drain cfg st nowMs = (st.queue, st.lastLeakMs) := by
  simp [drain, hskew]

theorem drain_forward (cfg : Config) (st : BucketState) (nowMs : Nat)
    (hfwd : st.lastLeakMs < nowMs) :
    drain cfg st nowMs = (st.queue - (nowMs - st.lastLeakMs) * cfg.leakPerMs, nowMs) := by
  simp [drain, Nat.not_le.mpr hfwd]

theorem step_clock_monotonic (cfg : Config) (st : BucketState) (op : Op) :
    st.lastLeakMs ≤ (step cfg st op).1.lastLeakMs ∧
      (step cfg st op).2.effectiveTimeMs = (step cfg st op).1.lastLeakMs := by
  unfold step drain
  by_cases hskew : op.timestampMs ≤ st.lastLeakMs
  · simp [hskew]
    split <;> simp
  · have hlt : st.lastLeakMs < op.timestampMs := Nat.lt_of_not_le hskew
    simp [hskew]
    split <;> simp <;> omega

theorem step_accept_eq (cfg : Config) (st : BucketState) (op : Op)
    (hacc : (drain cfg st op.timestampMs).1 + op.amount ≤ cfg.capacity) :
    (step cfg st op).2.outcome = Outcome.accepted ∧
      (step cfg st op).1.queue = (drain cfg st op.timestampMs).1 + op.amount ∧
      (step cfg st op).2.queueAfter = (step cfg st op).1.queue := by
  simp [step, hacc]

theorem step_overflow_eq (cfg : Config) (st : BucketState) (op : Op)
    (hovf : cfg.capacity < (drain cfg st op.timestampMs).1 + op.amount) :
    (step cfg st op).2.outcome = Outcome.overflow ∧
      (step cfg st op).1.queue = (drain cfg st op.timestampMs).1 ∧
      (step cfg st op).2.queueAfter = (step cfg st op).1.queue := by
  have hnot : ¬ (drain cfg st op.timestampMs).1 + op.amount ≤ cfg.capacity := Nat.not_le_of_gt hovf
  simp [step, hnot]

theorem evaluate_queue_le_capacity (input : SpecInput) :
    (evaluate input).finalState.queue ≤ input.config.capacity := by
  unfold evaluate
  exact runSteps_queue_le_capacity input.config (initState input.config) input.ops (Nat.zero_le _)

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).decisions.map Decision.id = input.ops.map Op.id ∧
      (evaluate input).acceptedCount + (evaluate input).overflowCount = input.ops.length := by
  have hmap : (evaluate input).decisions.map Decision.id = input.ops.map Op.id := by
    simpa [evaluate] using runSteps_map_id input.config (initState input.config) input.ops
  have hlen : (evaluate input).decisions.length = input.ops.length := by
    have h := congrArg List.length hmap
    simpa using h
  refine ⟨hmap, ?_⟩
  simpa [evaluate, ← hlen] using countOutcome_sum (evaluate input).decisions

end Specs.LeakyBucket
