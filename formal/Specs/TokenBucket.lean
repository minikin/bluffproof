import Lean.Data.Json
import Specs.OracleWire

namespace Specs.TokenBucket

open Lean (FromJson ToJson)

structure Config where
  capacity : Nat
  initialTokens : Nat
  refillPerMs : Nat
  initialTimeMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure Request where
  requestId : Nat
  timestampMs : Nat
  cost : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Outcome where
  | allowed
  | denied
  | duplicate
  deriving Repr, DecidableEq, FromJson, ToJson

structure Decision where
  requestId : Nat
  outcome : Outcome
  remainingTokens : Nat
  effectiveTimeMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure BucketState where
  tokens : Nat
  lastRefillMs : Nat
  seenIds : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure OracleRequest where
  config : Config
  requests : List Request
  deriving Repr, DecidableEq, FromJson, ToJson

structure OracleResponse where
  finalState : BucketState
  decisions : List Decision
  allowedCount : Nat
  deniedCount : Nat
  duplicateCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def initState (cfg : Config) : BucketState :=
  { tokens := Nat.min cfg.initialTokens cfg.capacity
    lastRefillMs := cfg.initialTimeMs
    seenIds := [] }

def refill (cfg : Config) (st : BucketState) (nowMs : Nat) : Nat × Nat :=
  if nowMs ≤ st.lastRefillMs then
    (Nat.min st.tokens cfg.capacity, st.lastRefillMs)
  else
    let elapsed := nowMs - st.lastRefillMs
    let gained := elapsed * cfg.refillPerMs
    (Nat.min cfg.capacity (st.tokens + gained), nowMs)

def step (cfg : Config) (st : BucketState) (r : Request) : BucketState × Decision :=
  -- Check replay before refill so duplicate requests cannot advance the clock or refill tokens.
  if r.requestId ∈ st.seenIds then
    ( st
    , { requestId := r.requestId
        outcome := Outcome.duplicate
        remainingTokens := st.tokens
        effectiveTimeMs := st.lastRefillMs } )
  else
    let (avail, effTime) := refill cfg st r.timestampMs
    if r.cost ≤ avail then
      let remaining := avail - r.cost
      ( { tokens := remaining
          lastRefillMs := effTime
          seenIds := st.seenIds ++ [r.requestId] }
      , { requestId := r.requestId
          outcome := Outcome.allowed
          remainingTokens := remaining
          effectiveTimeMs := effTime } )
    else
      ( { tokens := avail
          lastRefillMs := effTime
          seenIds := st.seenIds }
      , { requestId := r.requestId
          outcome := Outcome.denied
          remainingTokens := avail
          effectiveTimeMs := effTime } )

def runSteps (cfg : Config) (st : BucketState) : List Request → BucketState × List Decision
  | [] => (st, [])
  | r :: rs =>
      let (st', d) := step cfg st r
      let (finalSt, ds) := runSteps cfg st' rs
      (finalSt, d :: ds)

def countOutcome (target : Outcome) (decs : List Decision) : Nat :=
  (decs.filter (fun d => decide (d.outcome = target))).length

def evaluate (input : OracleRequest) : OracleResponse :=
  let (finalSt, decs) := runSteps input.config (initState input.config) input.requests
  { finalState := finalSt
    decisions := decs
    allowedCount := countOutcome Outcome.allowed decs
    deniedCount := countOutcome Outcome.denied decs
    duplicateCount := countOutcome Outcome.duplicate decs }

example :
    evaluate
      { config := { capacity := 10, initialTokens := 4, refillPerMs := 2, initialTimeMs := 100 }
        requests :=
          [ { requestId := 1, timestampMs := 102, cost := 6 }
          , { requestId := 2, timestampMs := 102, cost := 5 }
          , { requestId := 1, timestampMs := 105, cost := 1 }
          , { requestId := 2, timestampMs := 104, cost := 5 } ] } =
      { finalState := { tokens := 1, lastRefillMs := 104, seenIds := [1, 2] }
        decisions :=
          [ { requestId := 1, outcome := Outcome.allowed, remainingTokens := 2, effectiveTimeMs := 102 }
          , { requestId := 2, outcome := Outcome.denied, remainingTokens := 2, effectiveTimeMs := 102 }
          , { requestId := 1, outcome := Outcome.duplicate, remainingTokens := 2, effectiveTimeMs := 102 }
          , { requestId := 2, outcome := Outcome.allowed, remainingTokens := 1, effectiveTimeMs := 104 } ]
        allowedCount := 2
        deniedCount := 1
        duplicateCount := 1 } := by
  decide

example :
    evaluate
      { config := { capacity := 5, initialTokens := 99, refillPerMs := 3, initialTimeMs := 50 }
        requests := [ { requestId := 7, timestampMs := 20, cost := 5 } ] } =
      { finalState := { tokens := 0, lastRefillMs := 50, seenIds := [7] }
        decisions :=
          [ { requestId := 7, outcome := Outcome.allowed, remainingTokens := 0, effectiveTimeMs := 50 } ]
        allowedCount := 1
        deniedCount := 0
        duplicateCount := 0 } := by
  decide

example :
    evaluate
      { config := { capacity := 0, initialTokens := 0, refillPerMs := 9007199254740991, initialTimeMs := 0 }
        requests := [ { requestId := 1, timestampMs := 9007199254740991, cost := 0 } ] } =
      { finalState := { tokens := 0, lastRefillMs := 9007199254740991, seenIds := [1] }
        decisions :=
          [ { requestId := 1, outcome := Outcome.allowed, remainingTokens := 0, effectiveTimeMs := 9007199254740991 } ]
        allowedCount := 1
        deniedCount := 0
        duplicateCount := 0 } := by
  decide

example :
    evaluate
      { config := { capacity := 20, initialTokens := 2, refillPerMs := 5, initialTimeMs := 10 }
        requests := [ { requestId := 9, timestampMs := 13, cost := 10 } ] } =
      { finalState := { tokens := 7, lastRefillMs := 13, seenIds := [9] }
        decisions :=
          [ { requestId := 9, outcome := Outcome.allowed, remainingTokens := 7, effectiveTimeMs := 13 } ]
        allowedCount := 1
        deniedCount := 0
        duplicateCount := 0 } := by
  decide

example :
    evaluate
      { config := { capacity := 100, initialTokens := 4, refillPerMs := 2, initialTimeMs := 100 }
        requests :=
          [ { requestId := 1, timestampMs := 103, cost := 50 }
          , { requestId := 2, timestampMs := 101, cost := 7 }
          , { requestId := 3, timestampMs := 103, cost := 99 } ] } =
      { finalState := { tokens := 3, lastRefillMs := 103, seenIds := [2] }
        decisions :=
          [ { requestId := 1, outcome := Outcome.denied, remainingTokens := 10, effectiveTimeMs := 103 }
          , { requestId := 2, outcome := Outcome.allowed, remainingTokens := 3, effectiveTimeMs := 103 }
          , { requestId := 3, outcome := Outcome.denied, remainingTokens := 3, effectiveTimeMs := 103 } ]
        allowedCount := 1
        deniedCount := 2
        duplicateCount := 0 } := by
  decide

private theorem refill_tokens_le_capacity (cfg : Config) (st : BucketState) (nowMs : Nat) :
    (refill cfg st nowMs).1 ≤ cfg.capacity := by
  unfold refill
  split
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_left _ _

private theorem step_tokens_le_capacity (cfg : Config) (st : BucketState) (r : Request)
    (hst : st.tokens ≤ cfg.capacity) :
    (step cfg st r).1.tokens ≤ cfg.capacity := by
  unfold step
  split
  · exact hst
  · have href := refill_tokens_le_capacity cfg st r.timestampMs
    dsimp only
    split <;> dsimp only <;> omega

private theorem runSteps_tokens_le_capacity (cfg : Config) (st : BucketState) (rs : List Request)
    (hst : st.tokens ≤ cfg.capacity) :
    (runSteps cfg st rs).1.tokens ≤ cfg.capacity := by
  induction rs generalizing st with
  | nil => exact hst
  | cons r rs ih =>
    simpa [runSteps] using ih (step cfg st r).1 (step_tokens_le_capacity cfg st r hst)

private theorem step_requestId (cfg : Config) (st : BucketState) (r : Request) :
    (step cfg st r).2.requestId = r.requestId := by
  unfold step
  split
  · rfl
  · dsimp only
    split <;> rfl

private theorem runSteps_map_requestId (cfg : Config) (st : BucketState) (rs : List Request) :
    (runSteps cfg st rs).2.map Decision.requestId = rs.map Request.requestId := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih =>
    simp [runSteps, step_requestId, ih]

private theorem countOutcome_sum (decs : List Decision) :
    countOutcome Outcome.allowed decs + countOutcome Outcome.denied decs +
        countOutcome Outcome.duplicate decs =
      decs.length := by
  induction decs with
  | nil => rfl
  | cons d ds ih =>
    cases h : d.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

private theorem step_seenIds_step (cfg : Config) (st : BucketState) (r : Request)
    (hnodup : st.seenIds.Pairwise (· ≠ ·)) :
    (step cfg st r).1.seenIds.Pairwise (· ≠ ·) ∧
      (step cfg st r).1.seenIds.length =
        st.seenIds.length + if (step cfg st r).2.outcome = Outcome.allowed then 1 else 0 := by
  unfold step
  split
  · exact ⟨hnodup, by simp⟩
  · rename_i hfresh
    dsimp only
    split
    · refine ⟨?_, by simp⟩
      rw [List.pairwise_append]
      refine ⟨hnodup, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb hab
      simp at hb
      subst hb
      subst hab
      exact hfresh ha
    · exact ⟨hnodup, by simp⟩

private theorem runSteps_seenIds_nodup_and_count (cfg : Config) (st : BucketState) (rs : List Request)
    (hnodup : st.seenIds.Pairwise (· ≠ ·)) :
    (runSteps cfg st rs).1.seenIds.Pairwise (· ≠ ·) ∧
      (runSteps cfg st rs).1.seenIds.length =
        st.seenIds.length + countOutcome Outcome.allowed (runSteps cfg st rs).2 := by
  induction rs generalizing st with
  | nil => exact ⟨hnodup, by simp [runSteps, countOutcome]⟩
  | cons r rs ih =>
    have ⟨hstep_nodup, hstep_len⟩ := step_seenIds_step cfg st r hnodup
    have ⟨hih_nodup, hih_len⟩ := ih (step cfg st r).1 hstep_nodup
    refine ⟨hih_nodup, ?_⟩
    simp only [runSteps]
    rw [hih_len, hstep_len]
    cases h : (step cfg st r).2.outcome <;> simp [countOutcome, h] <;> omega

theorem initState_tokens_le_capacity (cfg : Config) :
    (initState cfg).tokens ≤ cfg.capacity := by
  exact Nat.min_le_right cfg.initialTokens cfg.capacity

theorem evaluate_tokens_le_capacity (req : OracleRequest) :
    (evaluate req).finalState.tokens ≤ req.config.capacity := by
  unfold evaluate
  exact runSteps_tokens_le_capacity req.config (initState req.config) req.requests
    (Nat.min_le_right _ _)

theorem step_clock_monotonic (cfg : Config) (st : BucketState) (r : Request) :
    st.lastRefillMs ≤ (step cfg st r).1.lastRefillMs ∧
      (step cfg st r).2.effectiveTimeMs = (step cfg st r).1.lastRefillMs := by
  by_cases hdup : r.requestId ∈ st.seenIds
  · simp [step, hdup]
  · by_cases htime : r.timestampMs ≤ st.lastRefillMs
    · simp [step, refill, hdup, htime]
      split <;> simp
    · simp [step, refill, hdup, htime]
      split <;> simp <;> omega

theorem step_duplicate_idempotent (cfg : Config) (st : BucketState) (r : Request)
    (hdup : r.requestId ∈ st.seenIds) :
    (step cfg st r).1 = st ∧
      (step cfg st r).2.outcome = Outcome.duplicate ∧
      (step cfg st r).2.remainingTokens = st.tokens := by
  simp [step, hdup]

theorem step_zero_cost_allowed (cfg : Config) (st : BucketState) (r : Request)
    (hfresh : r.requestId ∉ st.seenIds) (hzero : r.cost = 0) :
    (step cfg st r).2.outcome = Outcome.allowed ∧
      (step cfg st r).1.tokens = (refill cfg st r.timestampMs).1 ∧
      r.requestId ∈ (step cfg st r).1.seenIds := by
  simp [step, hfresh, hzero]

theorem step_denied_preserves_tokens_and_seen (cfg : Config) (st : BucketState) (r : Request)
    (hfresh : r.requestId ∉ st.seenIds) (hcost : (refill cfg st r.timestampMs).1 < r.cost) :
    (step cfg st r).2.outcome = Outcome.denied ∧
      (step cfg st r).1.tokens = (refill cfg st r.timestampMs).1 ∧
      (step cfg st r).1.seenIds = st.seenIds := by
  have hnot : ¬ r.cost ≤ (refill cfg st r.timestampMs).1 := Nat.not_le_of_gt hcost
  simp [step, hfresh, hnot]

theorem step_allowed_exact_deduction (cfg : Config) (st : BucketState) (r : Request)
    (hfresh : r.requestId ∉ st.seenIds) (hcost : r.cost ≤ (refill cfg st r.timestampMs).1) :
    (step cfg st r).2.outcome = Outcome.allowed ∧
      (step cfg st r).1.tokens + r.cost = (refill cfg st r.timestampMs).1 ∧
      (∀ id, id ∈ st.seenIds → id ∈ (step cfg st r).1.seenIds) ∧
      r.requestId ∈ (step cfg st r).1.seenIds := by
  simp [step, hfresh, hcost, Nat.sub_add_cancel]
  exact fun _ => Or.inl

theorem evaluate_trace_accounting (req : OracleRequest) :
    (evaluate req).decisions.map Decision.requestId = req.requests.map Request.requestId ∧
      (evaluate req).allowedCount + (evaluate req).deniedCount + (evaluate req).duplicateCount =
        req.requests.length := by
  have hmap :
      (evaluate req).decisions.map Decision.requestId = req.requests.map Request.requestId := by
    simpa [evaluate] using runSteps_map_requestId req.config (initState req.config) req.requests
  have hlen : (evaluate req).decisions.length = req.requests.length := by
    have h := congrArg List.length hmap
    simpa using h
  refine ⟨hmap, ?_⟩
  simpa [evaluate, ← hlen] using countOutcome_sum (evaluate req).decisions

theorem evaluate_seenIds_nodup_and_count (req : OracleRequest) :
    (evaluate req).finalState.seenIds.Pairwise (· ≠ ·) ∧
      (evaluate req).finalState.seenIds.length = (evaluate req).allowedCount := by
  have ⟨hnodup, hlen⟩ :=
    runSteps_seenIds_nodup_and_count req.config (initState req.config) req.requests List.Pairwise.nil
  refine ⟨?_, ?_⟩
  · simpa [evaluate] using hnodup
  · simpa [evaluate, initState] using hlen

theorem initState_eq (cfg : Config) :
    initState cfg =
      { tokens := Nat.min cfg.initialTokens cfg.capacity
        lastRefillMs := cfg.initialTimeMs
        seenIds := [] } :=
  rfl

theorem refill_skew (cfg : Config) (st : BucketState) (nowMs : Nat)
    (hskew : nowMs ≤ st.lastRefillMs) (hcap : st.tokens ≤ cfg.capacity) :
    refill cfg st nowMs = (st.tokens, st.lastRefillMs) := by
  simp [refill, hskew, Nat.min_eq_left hcap]

theorem refill_forward (cfg : Config) (st : BucketState) (nowMs : Nat)
    (hfwd : st.lastRefillMs < nowMs) :
    refill cfg st nowMs =
      (Nat.min cfg.capacity (st.tokens + (nowMs - st.lastRefillMs) * cfg.refillPerMs), nowMs) := by
  simp [refill, Nat.not_le.mpr hfwd]

theorem step_fresh_decision (cfg : Config) (st : BucketState) (r : Request)
    (hfresh : r.requestId ∉ st.seenIds) :
    (step cfg st r).2.remainingTokens = (step cfg st r).1.tokens ∧
      (step cfg st r).1.lastRefillMs = (refill cfg st r.timestampMs).2 ∧
      ((step cfg st r).2.outcome = Outcome.allowed →
        (step cfg st r).1.seenIds = st.seenIds ++ [r.requestId]) := by
  simp only [step, hfresh, ite_false]
  split <;> simp

theorem evaluate_counts_eq (req : OracleRequest) :
    (evaluate req).allowedCount = countOutcome Outcome.allowed (evaluate req).decisions ∧
      (evaluate req).deniedCount = countOutcome Outcome.denied (evaluate req).decisions ∧
      (evaluate req).duplicateCount = countOutcome Outcome.duplicate (evaluate req).decisions :=
  ⟨rfl, rfl, rfl⟩

theorem runSteps_cons (cfg : Config) (st : BucketState) (r : Request) (rs : List Request) :
    runSteps cfg st (r :: rs) =
      ((runSteps cfg (step cfg st r).1 rs).1, (step cfg st r).2 :: (runSteps cfg (step cfg st r).1 rs).2) :=
  rfl

section Wire
open Specs.OracleWire

private def validateKeys (j : Lean.Json) : Except String Unit := do
  checkExactKeys "payload" ["config", "requests"] j
  let cfgJson ← getObjField "payload" "config" j
  checkExactKeys "config" ["capacity", "initialTokens", "refillPerMs", "initialTimeMs"] cfgJson
  let reqsJson ← getObjField "payload" "requests" j
  let reqElems ← getArrElems "requests" reqsJson
  for (item, idx) in reqElems.zipIdx do
    checkExactKeys s!"requests[{idx}]" ["requestId", "timestampMs", "cost"] item

private def validateRequest (req : OracleRequest) : Except String Unit := do
  checkSafeNat "config.capacity" req.config.capacity
  checkSafeNat "config.initialTokens" req.config.initialTokens
  checkSafeNat "config.refillPerMs" req.config.refillPerMs
  checkSafeNat "config.initialTimeMs" req.config.initialTimeMs
  for r in req.requests do
    checkSafeNat "request.requestId" r.requestId
    checkSafeNat "request.timestampMs" r.timestampMs
    checkSafeNat "request.cost" r.cost

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  validateKeys j
  let req ← Lean.fromJson? (α := OracleRequest) j
  validateRequest req
  pure (Lean.toJson (evaluate req))

end Wire

end Specs.TokenBucket
