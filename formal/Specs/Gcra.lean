import Lean.Data.Json
import Specs.OracleWire

namespace Specs.Gcra

open Lean (FromJson ToJson)

structure Config where
  emissionInterval : Nat
  delayTolerance : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure Request where
  timestampMs : Nat
  cost : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Outcome where
  | allowed
  | denied
  deriving Repr, DecidableEq, FromJson, ToJson

structure GcraState where
  tat : Nat
  deriving Repr, DecidableEq

structure WireState where
  tatCapped : Nat
  tatOverflowed : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure Decision where
  timestampMs : Nat
  cost : Nat
  outcome : Outcome
  tatCapped : Nat
  tatOverflowed : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  config : Config
  requests : List Request
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : WireState
  decisions : List Decision
  allowedCount : Nat
  deniedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def initState : GcraState :=
  { tat := 0 }

def toWireState (st : GcraState) : WireState :=
  { tatCapped := Nat.min st.tat OracleWire.maxSafeInt
    tatOverflowed := decide (OracleWire.maxSafeInt < st.tat) }

def step (cfg : Config) (st : GcraState) (req : Request) : GcraState × Decision :=
  let base := Nat.max req.timestampMs st.tat
  if req.timestampMs + cfg.delayTolerance ≥ base then
    let nextSt : GcraState := { tat := base + req.cost * cfg.emissionInterval }
    let wire := toWireState nextSt
    ( nextSt
    , { timestampMs := req.timestampMs
        cost := req.cost
        outcome := Outcome.allowed
        tatCapped := wire.tatCapped
        tatOverflowed := wire.tatOverflowed } )
  else
    let wire := toWireState st
    ( st
    , { timestampMs := req.timestampMs
        cost := req.cost
        outcome := Outcome.denied
        tatCapped := wire.tatCapped
        tatOverflowed := wire.tatOverflowed } )

def runSteps (cfg : Config) (st : GcraState) : List Request → GcraState × List Decision
  | [] => (st, [])
  | req :: rest =>
      let (st', dec) := step cfg st req
      let (finalSt, decs) := runSteps cfg st' rest
      (finalSt, dec :: decs)

def countOutcome (target : Outcome) (decs : List Decision) : Nat :=
  (decs.filter (fun d => decide (d.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, decs) := runSteps input.config initState input.requests
  { finalState := toWireState finalSt
    decisions := decs
    allowedCount := countOutcome Outcome.allowed decs
    deniedCount := countOutcome Outcome.denied decs }

private def validateKeys (j : Lean.Json) : Except String Unit := do
  OracleWire.checkExactKeys "payload" ["config", "requests"] j
  let cfgJson ← OracleWire.getObjField "payload" "config" j
  OracleWire.checkExactKeys "config" ["emissionInterval", "delayTolerance"] cfgJson
  let reqsJson ← OracleWire.getObjField "payload" "requests" j
  let reqElems ← OracleWire.getArrElems "requests" reqsJson
  for (item, idx) in reqElems.zipIdx do
    OracleWire.checkExactKeys s!"requests[{idx}]" ["timestampMs", "cost"] item

private def validateInput (input : SpecInput) : Except String Unit := do
  OracleWire.checkSafeNat "config.emissionInterval" input.config.emissionInterval
  OracleWire.checkSafeNat "config.delayTolerance" input.config.delayTolerance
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
      { config := { emissionInterval := 7, delayTolerance := 11 }
        requests :=
          [ { timestampMs := 100, cost := 3 }
          , { timestampMs := 110, cost := 1 }
          , { timestampMs := 116, cost := 1 }
          , { timestampMs := 117, cost := 0 }
          , { timestampMs := 140, cost := 2 } ] } =
      { finalState := { tatCapped := 154, tatOverflowed := false }
        decisions :=
          [ { timestampMs := 100, cost := 3, outcome := Outcome.allowed, tatCapped := 121, tatOverflowed := false }
          , { timestampMs := 110, cost := 1, outcome := Outcome.allowed, tatCapped := 128, tatOverflowed := false }
          , { timestampMs := 116, cost := 1, outcome := Outcome.denied, tatCapped := 128, tatOverflowed := false }
          , { timestampMs := 117, cost := 0, outcome := Outcome.allowed, tatCapped := 128, tatOverflowed := false }
          , { timestampMs := 140, cost := 2, outcome := Outcome.allowed, tatCapped := 154, tatOverflowed := false } ]
        allowedCount := 4
        deniedCount := 1 } := by
  decide

example :
    evaluate
      { config := { emissionInterval := 9007199254740991, delayTolerance := 5 }
        requests :=
          [ { timestampMs := 10, cost := 2 }
          , { timestampMs := 9007199254740991, cost := 1 } ] } =
      { finalState := { tatCapped := 9007199254740991, tatOverflowed := true }
        decisions :=
          [ { timestampMs := 10, cost := 2, outcome := Outcome.allowed, tatCapped := 9007199254740991, tatOverflowed := true }
          , { timestampMs := 9007199254740991, cost := 1, outcome := Outcome.denied, tatCapped := 9007199254740991, tatOverflowed := true } ]
        allowedCount := 1
        deniedCount := 1 } := by
  decide +kernel

example :
    evaluate
      { config := { emissionInterval := 0, delayTolerance := 3 }
        requests :=
          [ { timestampMs := 50, cost := 99 }
          , { timestampMs := 40, cost := 5 } ] } =
      { finalState := { tatCapped := 50, tatOverflowed := false }
        decisions :=
          [ { timestampMs := 50, cost := 99, outcome := Outcome.allowed, tatCapped := 50, tatOverflowed := false }
          , { timestampMs := 40, cost := 5, outcome := Outcome.denied, tatCapped := 50, tatOverflowed := false } ]
        allowedCount := 1
        deniedCount := 1 } := by
  decide +kernel

private theorem runSteps_len (cfg : Config) (st : GcraState) (reqs : List Request) :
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
    initState = { tat := 0 } :=
  rfl

theorem step_allow_iff (cfg : Config) (st : GcraState) (req : Request) :
    (step cfg st req).2.outcome = Outcome.allowed ↔
      req.timestampMs + cfg.delayTolerance ≥ Nat.max req.timestampMs st.tat := by
  unfold step
  dsimp only
  split <;> simp_all

theorem step_allowed_tat (cfg : Config) (st : GcraState) (req : Request)
    (hallow : req.timestampMs + cfg.delayTolerance ≥ Nat.max req.timestampMs st.tat) :
    (step cfg st req).1.tat =
      Nat.max req.timestampMs st.tat + req.cost * cfg.emissionInterval := by
  simp [step, hallow]

theorem step_denied_tat (cfg : Config) (st : GcraState) (req : Request)
    (hdeny : req.timestampMs + cfg.delayTolerance < Nat.max req.timestampMs st.tat) :
    (step cfg st req).2.outcome = Outcome.denied ∧ (step cfg st req).1 = st := by
  have hnot : ¬ req.timestampMs + cfg.delayTolerance ≥ Nat.max req.timestampMs st.tat :=
    Nat.not_le_of_gt hdeny
  simp [step, hnot]

theorem step_tat_monotonic (cfg : Config) (st : GcraState) (req : Request) :
    st.tat ≤ (step cfg st req).1.tat := by
  unfold step
  dsimp only
  split
  · dsimp only
    have hmax : st.tat ≤ Nat.max req.timestampMs st.tat := Nat.le_max_right _ _
    omega
  · exact Nat.le_refl _

theorem step_decision_matches_state (cfg : Config) (st : GcraState) (req : Request) :
    (step cfg st req).2.tatCapped = Nat.min (step cfg st req).1.tat OracleWire.maxSafeInt ∧
      (step cfg st req).2.tatOverflowed = decide (OracleWire.maxSafeInt < (step cfg st req).1.tat) := by
  unfold step toWireState
  dsimp only
  split <;> simp

theorem evaluate_wire_tat_bounded (input : SpecInput) :
    (evaluate input).finalState.tatCapped ≤ OracleWire.maxSafeInt := by
  unfold evaluate toWireState
  exact Nat.min_le_right _ _

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).decisions.length = input.requests.length ∧
      (evaluate input).allowedCount + (evaluate input).deniedCount = input.requests.length := by
  have hlen : (evaluate input).decisions.length = input.requests.length := by
    simpa [evaluate] using runSteps_len input.config initState input.requests
  refine ⟨hlen, ?_⟩
  simpa [evaluate, ← hlen] using countOutcome_sum (evaluate input).decisions

end Specs.Gcra
