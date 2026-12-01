import Lean.Data.Json
import Specs.OracleWire

namespace Specs.SlidingWindow

open Lean (FromJson ToJson)

def basisPoints : Nat := 10000

structure Config where
  windowMs : Nat
  maxWeight : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure Request where
  timestampMs : Nat
  cost : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Outcome where
  | allowed
  | denied
  deriving Repr, DecidableEq, FromJson, ToJson

structure WindowState where
  prevCount : Nat
  curCount : Nat
  windowStart : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure Decision where
  timestampMs : Nat
  cost : Nat
  outcome : Outcome
  prevCount : Nat
  curCount : Nat
  windowStart : Nat
  weightedBpsCapped : Nat
  weightedExceededSafe : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  config : Config
  requests : List Request
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : WindowState
  decisions : List Decision
  allowedCount : Nat
  deniedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def initState : WindowState :=
  { prevCount := 0
    curCount := 0
    windowStart := 0 }

def rotateWindow (cfg : Config) (st : WindowState) (nowMs : Nat) : WindowState × Nat :=
  if cfg.windowMs = 0 then
    if nowMs ≤ st.windowStart then
      (st, 0)
    else
      ({ prevCount := 0, curCount := 0, windowStart := nowMs }, 0)
  else if nowMs < st.windowStart then
    (st, 0)
  else
    let delta := nowMs - st.windowStart
    let steps := delta / cfg.windowMs
    let elapsed := delta % cfg.windowMs
    if steps = 0 then
      (st, elapsed)
    else if steps = 1 then
      ( { prevCount := st.curCount
          curCount := 0
          windowStart := st.windowStart + cfg.windowMs }
      , elapsed )
    else
      ( { prevCount := 0
          curCount := 0
          windowStart := st.windowStart + steps * cfg.windowMs }
      , elapsed )

def weightedBps (cfg : Config) (st : WindowState) (elapsed : Nat) : Nat :=
  if cfg.windowMs = 0 then
    st.curCount * basisPoints
  else
    (st.prevCount * (cfg.windowMs - elapsed) * basisPoints) / cfg.windowMs +
      st.curCount * basisPoints

def step (cfg : Config) (st : WindowState) (req : Request) : WindowState × Decision :=
  let (rotSt, elapsed) := rotateWindow cfg st req.timestampMs
  let w := weightedBps cfg rotSt elapsed
  let wCapped := Nat.min w OracleWire.maxSafeInt
  let wOver := decide (OracleWire.maxSafeInt < w)
  if w + req.cost * basisPoints ≤ cfg.maxWeight * basisPoints then
    let nextSt : WindowState := { rotSt with curCount := rotSt.curCount + req.cost }
    ( nextSt
    , { timestampMs := req.timestampMs
        cost := req.cost
        outcome := Outcome.allowed
        prevCount := nextSt.prevCount
        curCount := nextSt.curCount
        windowStart := nextSt.windowStart
        weightedBpsCapped := wCapped
        weightedExceededSafe := wOver } )
  else
    ( rotSt
    , { timestampMs := req.timestampMs
        cost := req.cost
        outcome := Outcome.denied
        prevCount := rotSt.prevCount
        curCount := rotSt.curCount
        windowStart := rotSt.windowStart
        weightedBpsCapped := wCapped
        weightedExceededSafe := wOver } )

def runSteps (cfg : Config) (st : WindowState) : List Request → WindowState × List Decision
  | [] => (st, [])
  | req :: rest =>
      let (st', dec) := step cfg st req
      let (finalSt, decs) := runSteps cfg st' rest
      (finalSt, dec :: decs)

def countOutcome (target : Outcome) (decs : List Decision) : Nat :=
  (decs.filter (fun d => decide (d.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, decs) := runSteps input.config initState input.requests
  { finalState := finalSt
    decisions := decs
    allowedCount := countOutcome Outcome.allowed decs
    deniedCount := countOutcome Outcome.denied decs }

private def validateKeys (j : Lean.Json) : Except String Unit := do
  OracleWire.checkExactKeys "payload" ["config", "requests"] j
  let cfgJson ← OracleWire.getObjField "payload" "config" j
  OracleWire.checkExactKeys "config" ["windowMs", "maxWeight"] cfgJson
  let reqsJson ← OracleWire.getObjField "payload" "requests" j
  let reqElems ← OracleWire.getArrElems "requests" reqsJson
  for (item, idx) in reqElems.zipIdx do
    OracleWire.checkExactKeys s!"requests[{idx}]" ["timestampMs", "cost"] item

private def validateInput (input : SpecInput) : Except String Unit := do
  OracleWire.checkSafeNat "config.windowMs" input.config.windowMs
  OracleWire.checkSafeNat "config.maxWeight" input.config.maxWeight
  for req in input.requests do
    OracleWire.checkSafeNat "request.timestampMs" req.timestampMs
    OracleWire.checkSafeNat "request.cost" req.cost

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  validateKeys j
  let input ← Lean.fromJson? (α := SpecInput) j
  validateInput input
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { config := { windowMs := 7, maxWeight := 5 }
        requests :=
          [ { timestampMs := 2, cost := 3 }
          , { timestampMs := 9, cost := 2 }
          , { timestampMs := 10, cost := 3 }
          , { timestampMs := 25, cost := 5 } ] } =
      { finalState := { prevCount := 0, curCount := 5, windowStart := 21 }
        decisions :=
          [ { timestampMs := 2, cost := 3, outcome := Outcome.allowed, prevCount := 0, curCount := 3, windowStart := 0, weightedBpsCapped := 0, weightedExceededSafe := false }
          , { timestampMs := 9, cost := 2, outcome := Outcome.allowed, prevCount := 3, curCount := 2, windowStart := 7, weightedBpsCapped := 21428, weightedExceededSafe := false }
          , { timestampMs := 10, cost := 3, outcome := Outcome.denied, prevCount := 3, curCount := 2, windowStart := 7, weightedBpsCapped := 37142, weightedExceededSafe := false }
          , { timestampMs := 25, cost := 5, outcome := Outcome.allowed, prevCount := 0, curCount := 5, windowStart := 21, weightedBpsCapped := 0, weightedExceededSafe := false } ]
        allowedCount := 3
        deniedCount := 1 } := by
  decide +kernel

example :
    evaluate
      { config := { windowMs := 100, maxWeight := 10 }
        requests :=
          [ { timestampMs := 150, cost := 4 }
          , { timestampMs := 80, cost := 7 }
          , { timestampMs := 150, cost := 6 } ] } =
      { finalState := { prevCount := 0, curCount := 10, windowStart := 100 }
        decisions :=
          [ { timestampMs := 150, cost := 4, outcome := Outcome.allowed, prevCount := 0, curCount := 4, windowStart := 100, weightedBpsCapped := 0, weightedExceededSafe := false }
          , { timestampMs := 80, cost := 7, outcome := Outcome.denied, prevCount := 0, curCount := 4, windowStart := 100, weightedBpsCapped := 40000, weightedExceededSafe := false }
          , { timestampMs := 150, cost := 6, outcome := Outcome.allowed, prevCount := 0, curCount := 10, windowStart := 100, weightedBpsCapped := 40000, weightedExceededSafe := false } ]
        allowedCount := 2
        deniedCount := 1 } := by
  decide +kernel

example :
    evaluate
      { config := { windowMs := 9007199254740991, maxWeight := 9007199254740991 }
        requests :=
          [ { timestampMs := 1, cost := 9007199254740991 }
          , { timestampMs := 9007199254740991, cost := 1 } ] } =
      { finalState := { prevCount := 9007199254740991, curCount := 0, windowStart := 9007199254740991 }
        decisions :=
          [ { timestampMs := 1, cost := 9007199254740991, outcome := Outcome.allowed, prevCount := 0, curCount := 9007199254740991, windowStart := 0, weightedBpsCapped := 0, weightedExceededSafe := false }
          , { timestampMs := 9007199254740991, cost := 1, outcome := Outcome.denied, prevCount := 9007199254740991, curCount := 0, windowStart := 9007199254740991, weightedBpsCapped := 9007199254740991, weightedExceededSafe := true } ]
        allowedCount := 1
        deniedCount := 1 } := by
  decide +kernel

private theorem rotateWindow_bounds (cfg : Config) (st : WindowState) (nowMs : Nat)
    (hprev : st.prevCount ≤ cfg.maxWeight) (hcur : st.curCount ≤ cfg.maxWeight) :
    (rotateWindow cfg st nowMs).1.prevCount ≤ cfg.maxWeight ∧
      (rotateWindow cfg st nowMs).1.curCount ≤ cfg.maxWeight := by
  unfold rotateWindow
  split
  · split
    · exact ⟨hprev, hcur⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · split
    · exact ⟨hprev, hcur⟩
    · dsimp only
      split
      · exact ⟨hprev, hcur⟩
      · split
        · exact ⟨hcur, Nat.zero_le _⟩
        · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem cur_mul_le_weighted (cfg : Config) (st : WindowState) (elapsed : Nat) :
    st.curCount * basisPoints ≤ weightedBps cfg st elapsed := by
  unfold weightedBps
  split
  · exact Nat.le_refl _
  · exact Nat.le_add_left _ _

private theorem step_counts_le_maxWeight (cfg : Config) (st : WindowState) (req : Request)
    (hprev : st.prevCount ≤ cfg.maxWeight) (hcur : st.curCount ≤ cfg.maxWeight) :
    (step cfg st req).1.prevCount ≤ cfg.maxWeight ∧
      (step cfg st req).1.curCount ≤ cfg.maxWeight := by
  unfold step
  have hrot := rotateWindow_bounds cfg st req.timestampMs hprev hcur
  have hmul := cur_mul_le_weighted cfg (rotateWindow cfg st req.timestampMs).1
    (rotateWindow cfg st req.timestampMs).2
  dsimp only
  split
  · refine ⟨hrot.1, ?_⟩
    have hle : ((rotateWindow cfg st req.timestampMs).1.curCount + req.cost) * basisPoints ≤
        cfg.maxWeight * basisPoints := by
      calc ((rotateWindow cfg st req.timestampMs).1.curCount + req.cost) * basisPoints
          = (rotateWindow cfg st req.timestampMs).1.curCount * basisPoints + req.cost * basisPoints := by
            rw [Nat.add_mul]
        _ ≤ weightedBps cfg (rotateWindow cfg st req.timestampMs).1 (rotateWindow cfg st req.timestampMs).2 +
            req.cost * basisPoints := Nat.add_le_add_right hmul _
        _ ≤ cfg.maxWeight * basisPoints := by assumption
    exact Nat.le_of_mul_le_mul_right hle (by decide : 0 < basisPoints)
  · exact hrot

private theorem runSteps_counts_le_maxWeight (cfg : Config) (st : WindowState) (reqs : List Request)
    (hprev : st.prevCount ≤ cfg.maxWeight) (hcur : st.curCount ≤ cfg.maxWeight) :
    (runSteps cfg st reqs).1.prevCount ≤ cfg.maxWeight ∧
      (runSteps cfg st reqs).1.curCount ≤ cfg.maxWeight := by
  induction reqs generalizing st with
  | nil => exact ⟨hprev, hcur⟩
  | cons req rest ih =>
      have hstep := step_counts_le_maxWeight cfg st req hprev hcur
      simpa [runSteps] using ih (step cfg st req).1 hstep.1 hstep.2

private theorem rotateWindow_windowStart_le (cfg : Config) (st : WindowState) (nowMs : Nat) :
    st.windowStart ≤ (rotateWindow cfg st nowMs).1.windowStart := by
  unfold rotateWindow
  split
  · split
    · exact Nat.le_refl _
    · dsimp only
      omega
  · split
    · exact Nat.le_refl _
    · dsimp only
      split
      · exact Nat.le_refl _
      · split <;> dsimp only <;> exact Nat.le_add_right _ _

private theorem runSteps_len (cfg : Config) (st : WindowState) (reqs : List Request) :
    (runSteps cfg st reqs).2.length = reqs.length := by
  induction reqs generalizing st with
  | nil => rfl
  | cons req rest ih =>
      simp [runSteps, ih]

private theorem countOutcome_sum (decs : List Decision) :
    countOutcome Outcome.allowed decs + countOutcome Outcome.denied decs = decs.length := by
  induction decs with
  | nil => rfl
  | cons d ds ih =>
      cases h : d.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

theorem initState_eq :
    initState = { prevCount := 0, curCount := 0, windowStart := 0 } :=
  rfl

theorem rotateWindow_skew (cfg : Config) (st : WindowState) (nowMs : Nat)
    (hw : 0 < cfg.windowMs) (hskew : nowMs < st.windowStart) :
    rotateWindow cfg st nowMs = (st, 0) := by
  have hne : cfg.windowMs ≠ 0 := Nat.ne_of_gt hw
  simp [rotateWindow, hne, hskew]

theorem rotateWindow_same (cfg : Config) (st : WindowState) (nowMs : Nat)
    (hw : 0 < cfg.windowMs) (hge : st.windowStart ≤ nowMs)
    (hlt : nowMs < st.windowStart + cfg.windowMs) :
    rotateWindow cfg st nowMs = (st, nowMs - st.windowStart) := by
  have hne : cfg.windowMs ≠ 0 := Nat.ne_of_gt hw
  have hnotlt : ¬ nowMs < st.windowStart := Nat.not_lt.mpr hge
  have hdelta : nowMs - st.windowStart < cfg.windowMs := by omega
  have hdiv : (nowMs - st.windowStart) / cfg.windowMs = 0 := Nat.div_eq_of_lt hdelta
  have hmod : (nowMs - st.windowStart) % cfg.windowMs = nowMs - st.windowStart :=
    Nat.mod_eq_of_lt hdelta
  simp [rotateWindow, hne, hnotlt, hdiv, hmod]

theorem rotateWindow_advance_one (cfg : Config) (st : WindowState) (nowMs : Nat)
    (hw : 0 < cfg.windowMs) (hge : st.windowStart + cfg.windowMs ≤ nowMs)
    (hlt : nowMs < st.windowStart + 2 * cfg.windowMs) :
    rotateWindow cfg st nowMs =
      ( { prevCount := st.curCount
          curCount := 0
          windowStart := st.windowStart + cfg.windowMs }
      , nowMs - (st.windowStart + cfg.windowMs) ) := by
  have hne : cfg.windowMs ≠ 0 := Nat.ne_of_gt hw
  have hnotlt : ¬ nowMs < st.windowStart := by omega
  have hdelta_lo : cfg.windowMs ≤ nowMs - st.windowStart := by omega
  have hdelta_hi : nowMs - st.windowStart < 2 * cfg.windowMs := by omega
  have hsub_lt : nowMs - st.windowStart - cfg.windowMs < cfg.windowMs := by omega
  have hdiv : (nowMs - st.windowStart) / cfg.windowMs = 1 := by
    rw [Nat.div_eq_sub_div hw hdelta_lo, Nat.div_eq_of_lt hsub_lt]
  have hmod : (nowMs - st.windowStart) % cfg.windowMs = nowMs - (st.windowStart + cfg.windowMs) := by
    rw [Nat.mod_eq_sub_mod hdelta_lo, Nat.mod_eq_of_lt hsub_lt]
    omega
  simp [rotateWindow, hne, hnotlt, hdiv, hmod]

theorem rotateWindow_advance_multi (cfg : Config) (st : WindowState) (nowMs : Nat)
    (hw : 0 < cfg.windowMs) (hge : st.windowStart + 2 * cfg.windowMs ≤ nowMs) :
    rotateWindow cfg st nowMs =
      ( { prevCount := 0
          curCount := 0
          windowStart := st.windowStart + ((nowMs - st.windowStart) / cfg.windowMs) * cfg.windowMs }
      , (nowMs - st.windowStart) % cfg.windowMs ) := by
  have hne : cfg.windowMs ≠ 0 := Nat.ne_of_gt hw
  have hnotlt : ¬ nowMs < st.windowStart := by omega
  have hdelta : 2 * cfg.windowMs ≤ nowMs - st.windowStart := by omega
  have hdiv_ge : 2 ≤ (nowMs - st.windowStart) / cfg.windowMs := by
    rw [Nat.le_div_iff_mul_le hw]
    simpa [Nat.mul_comm] using hdelta
  have hne0 : (nowMs - st.windowStart) / cfg.windowMs ≠ 0 := by omega
  have hne1 : (nowMs - st.windowStart) / cfg.windowMs ≠ 1 := by omega
  simp [rotateWindow, hne, hnotlt, hne0, hne1]

theorem step_windowStart_monotonic (cfg : Config) (st : WindowState) (req : Request) :
    st.windowStart ≤ (step cfg st req).1.windowStart := by
  unfold step
  have hrot := rotateWindow_windowStart_le cfg st req.timestampMs
  dsimp only
  split <;> dsimp only <;> exact hrot

theorem evaluate_counts_le_maxWeight (input : SpecInput) :
    (evaluate input).finalState.prevCount ≤ input.config.maxWeight ∧
      (evaluate input).finalState.curCount ≤ input.config.maxWeight := by
  unfold evaluate
  exact runSteps_counts_le_maxWeight input.config initState input.requests
    (Nat.zero_le _) (Nat.zero_le _)

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).decisions.length = input.requests.length ∧
      (evaluate input).allowedCount + (evaluate input).deniedCount = input.requests.length := by
  have hlen : (evaluate input).decisions.length = input.requests.length := by
    simpa [evaluate] using runSteps_len input.config initState input.requests
  refine ⟨hlen, ?_⟩
  simpa [evaluate, ← hlen] using countOutcome_sum (evaluate input).decisions

end Specs.SlidingWindow
