import Lean.Data.Json
import Specs.OracleWire

namespace Specs.TotpWindow

open Lean (FromJson Json ToJson)

structure Config where
  stepSec : Nat
  windowSteps : Nat
  lastAcceptedStep : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure TotpAttempt where
  nowSec : Nat
  candidateStep : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive VerifyReason where
  | accepted
  | invalidConfig
  | outOfWindow
  | replay
  deriving Repr, DecidableEq, FromJson, ToJson

structure TotpState where
  lastAcceptedStep : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure AttemptDecision where
  nowSec : Nat
  currentStep : Nat
  candidateStep : Nat
  windowStart : Nat
  windowEnd : Nat
  absDrift : Nat
  accepted : Bool
  reason : VerifyReason
  lastAcceptedStepAfter : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  config : Config
  attempts : List TotpAttempt
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : TotpState
  decisions : List AttemptDecision
  acceptedCount : Nat
  rejectedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def initState (cfg : Config) : TotpState :=
  { lastAcceptedStep := cfg.lastAcceptedStep }

def calcAbsDrift (candidateStep currentStep : Nat) : Nat :=
  if currentStep ≤ candidateStep then
    candidateStep - currentStep
  else
    currentStep - candidateStep

def step (cfg : Config) (st : TotpState) (attempt : TotpAttempt) : TotpState × AttemptDecision :=
  if cfg.stepSec == 0 then
    ( st
    , { nowSec := attempt.nowSec
        currentStep := 0
        candidateStep := attempt.candidateStep
        windowStart := 0
        windowEnd := 0
        absDrift := 0
        accepted := false
        reason := VerifyReason.invalidConfig
        lastAcceptedStepAfter := st.lastAcceptedStep } )
  else
    let currentStep := attempt.nowSec / cfg.stepSec
    let windowStart := currentStep - cfg.windowSteps
    let windowEndExact := currentStep + cfg.windowSteps
    let windowEnd := Nat.min OracleWire.maxSafeInt windowEndExact
    let absDrift := calcAbsDrift attempt.candidateStep currentStep
    if attempt.candidateStep < windowStart then
      ( st
      , { nowSec := attempt.nowSec
          currentStep := currentStep
          candidateStep := attempt.candidateStep
          windowStart := windowStart
          windowEnd := windowEnd
          absDrift := absDrift
          accepted := false
          reason := VerifyReason.outOfWindow
          lastAcceptedStepAfter := st.lastAcceptedStep } )
    else if windowEndExact < attempt.candidateStep then
      ( st
      , { nowSec := attempt.nowSec
          currentStep := currentStep
          candidateStep := attempt.candidateStep
          windowStart := windowStart
          windowEnd := windowEnd
          absDrift := absDrift
          accepted := false
          reason := VerifyReason.outOfWindow
          lastAcceptedStepAfter := st.lastAcceptedStep } )
    else if attempt.candidateStep ≤ st.lastAcceptedStep then
      ( st
      , { nowSec := attempt.nowSec
          currentStep := currentStep
          candidateStep := attempt.candidateStep
          windowStart := windowStart
          windowEnd := windowEnd
          absDrift := absDrift
          accepted := false
          reason := VerifyReason.replay
          lastAcceptedStepAfter := st.lastAcceptedStep } )
    else
      let nextSt : TotpState := { lastAcceptedStep := attempt.candidateStep }
      ( nextSt
      , { nowSec := attempt.nowSec
          currentStep := currentStep
          candidateStep := attempt.candidateStep
          windowStart := windowStart
          windowEnd := windowEnd
          absDrift := absDrift
          accepted := true
          reason := VerifyReason.accepted
          lastAcceptedStepAfter := attempt.candidateStep } )

def runSteps (cfg : Config) (st : TotpState) :
    List TotpAttempt → TotpState × List AttemptDecision
  | [] => (st, [])
  | a :: rest =>
      let (st', dec) := step cfg st a
      let (finalSt, decs) := runSteps cfg st' rest
      (finalSt, dec :: decs)

def countAccepted (decs : List AttemptDecision) : Nat :=
  (decs.filter (fun d => d.accepted)).length

def countRejected (decs : List AttemptDecision) : Nat :=
  (decs.filter (fun d => !d.accepted)).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, decs) := runSteps input.config (initState input.config) input.attempts
  { finalState := finalSt
    decisions := decs
    acceptedCount := countAccepted decs
    rejectedCount := countRejected decs }

private def checkSafeNatField (ctx field : String) (j : Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← val.getNat?
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["config", "attempts"] j
  let cfgJson ← OracleWire.getObjField "payload" "config" j
  OracleWire.checkExactKeys "config" ["stepSec", "windowSteps", "lastAcceptedStep"] cfgJson
  checkSafeNatField "config" "stepSec" cfgJson
  checkSafeNatField "config" "windowSteps" cfgJson
  checkSafeNatField "config" "lastAcceptedStep" cfgJson
  let attemptsJson ← OracleWire.getObjField "payload" "attempts" j
  let elems ← OracleWire.getArrElems "attempts" attemptsJson
  OracleWire.checkSafeNat "attempts.length" elems.length
  for (item, idx) in elems.zipIdx do
    let ctx := s!"attempts[{idx}]"
    OracleWire.checkExactKeys ctx ["nowSec", "candidateStep"] item
    checkSafeNatField ctx "nowSec" item
    checkSafeNatField ctx "candidateStep" item
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { config := { stepSec := 30, windowSteps := 1, lastAcceptedStep := 99 }
        attempts :=
          [ { nowSec := 3005, candidateStep := 100 }
          , { nowSec := 3015, candidateStep := 100 }
          , { nowSec := 3030, candidateStep := 101 }
          , { nowSec := 3030, candidateStep := 100 }
          , { nowSec := 3030, candidateStep := 103 } ] } =
      { finalState := { lastAcceptedStep := 101 }
        decisions :=
          [ { nowSec := 3005, currentStep := 100, candidateStep := 100, windowStart := 99, windowEnd := 101, absDrift := 0, accepted := true, reason := VerifyReason.accepted, lastAcceptedStepAfter := 100 }
          , { nowSec := 3015, currentStep := 100, candidateStep := 100, windowStart := 99, windowEnd := 101, absDrift := 0, accepted := false, reason := VerifyReason.replay, lastAcceptedStepAfter := 100 }
          , { nowSec := 3030, currentStep := 101, candidateStep := 101, windowStart := 100, windowEnd := 102, absDrift := 0, accepted := true, reason := VerifyReason.accepted, lastAcceptedStepAfter := 101 }
          , { nowSec := 3030, currentStep := 101, candidateStep := 100, windowStart := 100, windowEnd := 102, absDrift := 1, accepted := false, reason := VerifyReason.replay, lastAcceptedStepAfter := 101 }
          , { nowSec := 3030, currentStep := 101, candidateStep := 103, windowStart := 100, windowEnd := 102, absDrift := 2, accepted := false, reason := VerifyReason.outOfWindow, lastAcceptedStepAfter := 101 } ]
        acceptedCount := 2
        rejectedCount := 3 } := by
  decide

example :
    evaluate
      { config := { stepSec := 30, windowSteps := 2, lastAcceptedStep := 0 }
        attempts :=
          [ { nowSec := 29, candidateStep := 0 }
          , { nowSec := 29, candidateStep := 2 }
          , { nowSec := 120, candidateStep := 3 } ] } =
      { finalState := { lastAcceptedStep := 3 }
        decisions :=
          [ { nowSec := 29, currentStep := 0, candidateStep := 0, windowStart := 0, windowEnd := 2, absDrift := 0, accepted := false, reason := VerifyReason.replay, lastAcceptedStepAfter := 0 }
          , { nowSec := 29, currentStep := 0, candidateStep := 2, windowStart := 0, windowEnd := 2, absDrift := 2, accepted := true, reason := VerifyReason.accepted, lastAcceptedStepAfter := 2 }
          , { nowSec := 120, currentStep := 4, candidateStep := 3, windowStart := 2, windowEnd := 6, absDrift := 1, accepted := true, reason := VerifyReason.accepted, lastAcceptedStepAfter := 3 } ]
        acceptedCount := 2
        rejectedCount := 1 } := by
  decide

example :
    evaluate
      { config := { stepSec := 0, windowSteps := 1, lastAcceptedStep := 50 }
        attempts := [ { nowSec := 3000, candidateStep := 100 } ] } =
      { finalState := { lastAcceptedStep := 50 }
        decisions :=
          [ { nowSec := 3000, currentStep := 0, candidateStep := 100, windowStart := 0, windowEnd := 0, absDrift := 0, accepted := false, reason := VerifyReason.invalidConfig, lastAcceptedStepAfter := 50 } ]
        acceptedCount := 0
        rejectedCount := 1 } := by
  decide

example :
    evaluate
      { config := { stepSec := 1, windowSteps := 5, lastAcceptedStep := 9007199254740989 }
        attempts := [ { nowSec := 9007199254740990, candidateStep := 9007199254740991 } ] } =
      { finalState := { lastAcceptedStep := 9007199254740991 }
        decisions :=
          [ { nowSec := 9007199254740990, currentStep := 9007199254740990, candidateStep := 9007199254740991, windowStart := 9007199254740985, windowEnd := 9007199254740991, absDrift := 1, accepted := true, reason := VerifyReason.accepted, lastAcceptedStepAfter := 9007199254740991 } ]
        acceptedCount := 1
        rejectedCount := 0 } := by
  decide

example :
    evaluate
      { config := { stepSec := 30, windowSteps := 1, lastAcceptedStep := 42 }
        attempts := [] } =
      { finalState := { lastAcceptedStep := 42 }
        decisions := []
        acceptedCount := 0
        rejectedCount := 0 } := by
  decide

private theorem step_state_monotone (cfg : Config) (st : TotpState) (a : TotpAttempt) :
    st.lastAcceptedStep ≤ (step cfg st a).1.lastAcceptedStep ∧
      (step cfg st a).2.lastAcceptedStepAfter = (step cfg st a).1.lastAcceptedStep := by
  unfold step
  by_cases hz : cfg.stepSec = 0
  · simp [hz]
  · simp only [hz, beq_iff_eq, ite_false]
    by_cases hlo : a.candidateStep < a.nowSec / cfg.stepSec - cfg.windowSteps
    · simp [hlo]
    · by_cases hhi : a.nowSec / cfg.stepSec + cfg.windowSteps < a.candidateStep
      · simp [hlo, hhi]
      · simp only [hlo, hhi, ite_false]
        by_cases hrep : a.candidateStep ≤ st.lastAcceptedStep
        · simp [hrep]
        · simp [hrep]; omega

private theorem runSteps_state_monotone (cfg : Config) (st : TotpState)
    (attempts : List TotpAttempt) :
    st.lastAcceptedStep ≤ (runSteps cfg st attempts).1.lastAcceptedStep := by
  induction attempts generalizing st with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
      exact Nat.le_trans (step_state_monotone cfg st a).1 (ih (step cfg st a).1)

private theorem runSteps_accepted_gt_init (cfg : Config) (st : TotpState)
    (attempts : List TotpAttempt) (d : AttemptDecision)
    (hd : d ∈ (runSteps cfg st attempts).2) (hacc : d.accepted = true) :
    st.lastAcceptedStep < d.candidateStep := by
  induction attempts generalizing st with
  | nil => simp [runSteps] at hd
  | cons a rest ih =>
      simp only [runSteps, List.mem_cons] at hd
      rcases hd with rfl | hd
      · unfold step at hacc
        by_cases hz : cfg.stepSec = 0
        · simp [hz] at hacc
        · simp only [hz, beq_iff_eq, ite_false] at hacc
          by_cases hlo : a.candidateStep < a.nowSec / cfg.stepSec - cfg.windowSteps
          · simp [hlo] at hacc
          · by_cases hhi : a.nowSec / cfg.stepSec + cfg.windowSteps < a.candidateStep
            · simp [hlo, hhi] at hacc
            · simp only [hlo, hhi, ite_false] at hacc
              by_cases hrep : a.candidateStep ≤ st.lastAcceptedStep
              · simp [hrep] at hacc
              · unfold step
                simp only [hz, beq_iff_eq, ite_false, hlo, hhi, hrep]
                omega
      · exact Nat.lt_of_le_of_lt (step_state_monotone cfg st a).1 (ih (step cfg st a).1 hd)

private theorem step_accepted_sets_watermark (cfg : Config) (st : TotpState) (a : TotpAttempt)
    (hacc : (step cfg st a).2.accepted = true) :
    (step cfg st a).1.lastAcceptedStep = a.candidateStep ∧
      (step cfg st a).2.candidateStep = a.candidateStep := by
  unfold step at hacc ⊢
  by_cases hz : cfg.stepSec = 0
  · simp [hz] at hacc
  · simp only [hz, beq_iff_eq, ite_false] at hacc ⊢
    by_cases hlo : a.candidateStep < a.nowSec / cfg.stepSec - cfg.windowSteps
    · simp [hlo] at hacc
    · by_cases hhi : a.nowSec / cfg.stepSec + cfg.windowSteps < a.candidateStep
      · simp [hlo, hhi] at hacc
      · simp only [hlo, hhi, ite_false] at hacc ⊢
        by_cases hrep : a.candidateStep ≤ st.lastAcceptedStep
        · simp [hrep] at hacc
        · simp [hrep]

private theorem runSteps_accepted_strictly_increasing (cfg : Config) (st : TotpState)
    (attempts : List TotpAttempt) :
    ∀ (i j : Nat) (hi : i < (runSteps cfg st attempts).2.length)
      (hj : j < (runSteps cfg st attempts).2.length),
      i < j →
      (runSteps cfg st attempts).2[i].accepted = true →
      (runSteps cfg st attempts).2[j].accepted = true →
      (runSteps cfg st attempts).2[i].candidateStep < (runSteps cfg st attempts).2[j].candidateStep := by
  induction attempts generalizing st with
  | nil =>
      intro i j hi
      simp [runSteps] at hi
  | cons a rest ih =>
      intro i j hi hj hij hai haj
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [runSteps, List.length_cons] at hj
              simp only [runSteps, List.getElem_cons_zero, List.getElem_cons_succ] at hai haj ⊢
              have hwm := step_accepted_sets_watermark cfg st a hai
              have hj' : j' < (runSteps cfg (step cfg st a).1 rest).2.length := by omega
              have hmem : (runSteps cfg (step cfg st a).1 rest).2[j'] ∈
                  (runSteps cfg (step cfg st a).1 rest).2 := List.getElem_mem hj'
              have hgt := runSteps_accepted_gt_init cfg (step cfg st a).1 rest
                (runSteps cfg (step cfg st a).1 rest).2[j'] hmem haj
              omega
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [runSteps, List.getElem_cons_succ, List.length_cons] at hi hj hai haj ⊢
              exact ih (step cfg st a).1 i' j' (by omega) (by omega) (by omega) hai haj

private theorem runSteps_len_and_counts (cfg : Config) (st : TotpState)
    (attempts : List TotpAttempt) :
    (runSteps cfg st attempts).2.length = attempts.length ∧
      countAccepted (runSteps cfg st attempts).2 + countRejected (runSteps cfg st attempts).2 =
        attempts.length := by
  induction attempts generalizing st with
  | nil => simp [runSteps, countAccepted, countRejected]
  | cons a rest ih =>
      have ih' := ih (step cfg st a).1
      cases ha : (step cfg st a).2.accepted <;>
        simp [runSteps, countAccepted, countRejected, ha] at ih' ⊢ <;>
        omega

theorem evaluate_empty_attempts (cfg : Config) :
    evaluate { config := cfg, attempts := [] } =
      { finalState := { lastAcceptedStep := cfg.lastAcceptedStep }
        decisions := []
        acceptedCount := 0
        rejectedCount := 0 } := by
  rfl

theorem step_invalid_config_rejected (cfg : Config) (st : TotpState) (a : TotpAttempt)
    (hz : cfg.stepSec = 0) :
    (step cfg st a).1 = st ∧
      (step cfg st a).2.accepted = false ∧
      (step cfg st a).2.reason = VerifyReason.invalidConfig := by
  simp [step, hz]

theorem step_out_of_window_rejected (cfg : Config) (st : TotpState) (a : TotpAttempt)
    (hpos : 0 < cfg.stepSec)
    (hout :
      a.candidateStep < a.nowSec / cfg.stepSec - cfg.windowSteps ∨
        a.nowSec / cfg.stepSec + cfg.windowSteps < a.candidateStep) :
    (step cfg st a).1 = st ∧
      (step cfg st a).2.accepted = false ∧
      (step cfg st a).2.reason = VerifyReason.outOfWindow := by
  have hne : cfg.stepSec ≠ 0 := Nat.ne_of_gt hpos
  unfold step
  rcases hout with hlo | hhi
  · simp [hne, hlo]
  · simp [hne, hhi]

theorem step_replay_rejected (cfg : Config) (st : TotpState) (a : TotpAttempt)
    (hpos : 0 < cfg.stepSec)
    (hlo : a.nowSec / cfg.stepSec - cfg.windowSteps ≤ a.candidateStep)
    (hhi : a.candidateStep ≤ a.nowSec / cfg.stepSec + cfg.windowSteps)
    (hrep : a.candidateStep ≤ st.lastAcceptedStep) :
    (step cfg st a).1 = st ∧
      (step cfg st a).2.accepted = false ∧
      (step cfg st a).2.reason = VerifyReason.replay := by
  have hne : cfg.stepSec ≠ 0 := Nat.ne_of_gt hpos
  have hnotlo : ¬ a.candidateStep < a.nowSec / cfg.stepSec - cfg.windowSteps := Nat.not_lt_of_ge hlo
  have hnothi : ¬ a.nowSec / cfg.stepSec + cfg.windowSteps < a.candidateStep := Nat.not_lt_of_ge hhi
  simp [step, hne, hnotlo, hnothi, hrep]

theorem step_accepted_advances (cfg : Config) (st : TotpState) (a : TotpAttempt)
    (hpos : 0 < cfg.stepSec)
    (hlo : a.nowSec / cfg.stepSec - cfg.windowSteps ≤ a.candidateStep)
    (hhi : a.candidateStep ≤ a.nowSec / cfg.stepSec + cfg.windowSteps)
    (hgt : st.lastAcceptedStep < a.candidateStep) :
    (step cfg st a).1.lastAcceptedStep = a.candidateStep ∧
      (step cfg st a).2.accepted = true ∧
      (step cfg st a).2.reason = VerifyReason.accepted ∧
      (step cfg st a).2.absDrift ≤ cfg.windowSteps := by
  have hne : cfg.stepSec ≠ 0 := Nat.ne_of_gt hpos
  have hnotlo : ¬ a.candidateStep < a.nowSec / cfg.stepSec - cfg.windowSteps := Nat.not_lt_of_ge hlo
  have hnothi : ¬ a.nowSec / cfg.stepSec + cfg.windowSteps < a.candidateStep := Nat.not_lt_of_ge hhi
  have hnotle : ¬ a.candidateStep ≤ st.lastAcceptedStep := Nat.not_le_of_gt hgt
  simp only [step, hne, beq_iff_eq, ite_false, hnotlo, hnothi, hnotle, calcAbsDrift, true_and]
  split <;> omega

theorem evaluate_lastAcceptedStep_monotonic (input : SpecInput) :
    input.config.lastAcceptedStep ≤ (evaluate input).finalState.lastAcceptedStep := by
  unfold evaluate
  exact runSteps_state_monotone input.config (initState input.config) input.attempts

theorem evaluate_accepted_steps_strictly_increasing (input : SpecInput)
    (i j : Nat)
    (hi : i < (evaluate input).decisions.length)
    (hj : j < (evaluate input).decisions.length)
    (hij : i < j)
    (hai : (evaluate input).decisions[i].accepted = true)
    (haj : (evaluate input).decisions[j].accepted = true) :
    (evaluate input).decisions[i].candidateStep < (evaluate input).decisions[j].candidateStep := by
  unfold evaluate at hi hj hai haj ⊢
  exact runSteps_accepted_strictly_increasing input.config (initState input.config) input.attempts
    i j hi hj hij hai haj

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).decisions.length = input.attempts.length ∧
      (evaluate input).acceptedCount + (evaluate input).rejectedCount = input.attempts.length := by
  unfold evaluate
  exact runSteps_len_and_counts input.config (initState input.config) input.attempts

end Specs.TotpWindow
