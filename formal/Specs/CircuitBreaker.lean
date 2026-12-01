import Lean.Data.Json
import Specs.OracleWire

namespace Specs.CircuitBreaker

open Lean (FromJson ToJson)

inductive EventKind where
  | probe
  | success
  | failure
  deriving Repr, DecidableEq, FromJson, ToJson

inductive BreakerState where
  | closed
  | open
  | halfOpen
  deriving Repr, DecidableEq, FromJson, ToJson

structure Config where
  failureThreshold : Nat
  openTimeoutMs : Nat
  halfOpenSuccesses : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure BreakerEvent where
  kind : EventKind
  timestampMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  config : Config
  events : List BreakerEvent
  deriving Repr, DecidableEq, FromJson, ToJson

structure Decision where
  kind : EventKind
  effectiveTimeMs : Nat
  allowed : Bool
  stateAfter : BreakerState
  consecutiveFailures : Nat
  halfOpenSuccesses : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure BreakerSnapshot where
  state : BreakerState
  consecutiveFailures : Nat
  halfOpenSuccesses : Nat
  openedAtMs : Nat
  lastTimestampMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : BreakerSnapshot
  decisions : List Decision
  allowedCount : Nat
  rejectedCount : Nat
  tripCount : Nat
  recoveryCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def effFailureThreshold (cfg : Config) : Nat :=
  Nat.max 1 cfg.failureThreshold

def effHalfOpenSuccesses (cfg : Config) : Nat :=
  Nat.max 1 cfg.halfOpenSuccesses

def initState : BreakerSnapshot :=
  { state := BreakerState.closed
    consecutiveFailures := 0
    halfOpenSuccesses := 0
    openedAtMs := 0
    lastTimestampMs := 0 }

def advanceCooldown (cfg : Config) (st : BreakerSnapshot) (nowMs : Nat) : BreakerSnapshot :=
  let effTime := Nat.max st.lastTimestampMs nowMs
  match st.state with
  | BreakerState.open =>
      if st.openedAtMs + cfg.openTimeoutMs ≤ effTime then
        { state := BreakerState.halfOpen
          consecutiveFailures := 0
          halfOpenSuccesses := 0
          openedAtMs := 0
          lastTimestampMs := effTime }
      else
        { st with lastTimestampMs := effTime }
  | _ => { st with lastTimestampMs := effTime }

structure StepOutcome where
  nextState : BreakerSnapshot
  decision : Decision
  tripped : Bool
  recovered : Bool
  deriving Repr, DecidableEq

def mkDecision (kind : EventKind) (effTime : Nat) (allowed : Bool) (st : BreakerSnapshot) :
    Decision :=
  { kind := kind
    effectiveTimeMs := effTime
    allowed := allowed
    stateAfter := st.state
    consecutiveFailures := st.consecutiveFailures
    halfOpenSuccesses := st.halfOpenSuccesses }

def step (cfg : Config) (st : BreakerSnapshot) (ev : BreakerEvent) : StepOutcome :=
  let pre := advanceCooldown cfg st ev.timestampMs
  let effTime := pre.lastTimestampMs
  match pre.state with
  | BreakerState.open =>
      { nextState := pre
        decision := mkDecision ev.kind effTime false pre
        tripped := false
        recovered := false }
  | BreakerState.closed =>
      match ev.kind with
      | EventKind.probe =>
          { nextState := pre
            decision := mkDecision ev.kind effTime true pre
            tripped := false
            recovered := false }
      | EventKind.success =>
          let nextSt : BreakerSnapshot :=
            { state := BreakerState.closed
              consecutiveFailures := 0
              halfOpenSuccesses := 0
              openedAtMs := 0
              lastTimestampMs := effTime }
          { nextState := nextSt
            decision := mkDecision ev.kind effTime true nextSt
            tripped := false
            recovered := false }
      | EventKind.failure =>
          let nextFailures := pre.consecutiveFailures + 1
          if effFailureThreshold cfg ≤ nextFailures then
            let nextSt : BreakerSnapshot :=
              { state := BreakerState.open
                consecutiveFailures := 0
                halfOpenSuccesses := 0
                openedAtMs := effTime
                lastTimestampMs := effTime }
            { nextState := nextSt
              decision := mkDecision ev.kind effTime true nextSt
              tripped := true
              recovered := false }
          else
            let nextSt : BreakerSnapshot :=
              { state := BreakerState.closed
                consecutiveFailures := nextFailures
                halfOpenSuccesses := 0
                openedAtMs := 0
                lastTimestampMs := effTime }
            { nextState := nextSt
              decision := mkDecision ev.kind effTime true nextSt
              tripped := false
              recovered := false }
  | BreakerState.halfOpen =>
      match ev.kind with
      | EventKind.probe =>
          { nextState := pre
            decision := mkDecision ev.kind effTime true pre
            tripped := false
            recovered := false }
      | EventKind.success =>
          let nextSuccesses := pre.halfOpenSuccesses + 1
          if effHalfOpenSuccesses cfg ≤ nextSuccesses then
            let nextSt : BreakerSnapshot :=
              { state := BreakerState.closed
                consecutiveFailures := 0
                halfOpenSuccesses := 0
                openedAtMs := 0
                lastTimestampMs := effTime }
            { nextState := nextSt
              decision := mkDecision ev.kind effTime true nextSt
              tripped := false
              recovered := true }
          else
            let nextSt : BreakerSnapshot :=
              { state := BreakerState.halfOpen
                consecutiveFailures := 0
                halfOpenSuccesses := nextSuccesses
                openedAtMs := 0
                lastTimestampMs := effTime }
            { nextState := nextSt
              decision := mkDecision ev.kind effTime true nextSt
              tripped := false
              recovered := false }
      | EventKind.failure =>
          let nextSt : BreakerSnapshot :=
            { state := BreakerState.open
              consecutiveFailures := 0
              halfOpenSuccesses := 0
              openedAtMs := effTime
              lastTimestampMs := effTime }
          { nextState := nextSt
            decision := mkDecision ev.kind effTime true nextSt
            tripped := true
            recovered := false }

structure RunAcc where
  state : BreakerSnapshot
  decisions : List Decision
  allowedCount : Nat
  rejectedCount : Nat
  tripCount : Nat
  recoveryCount : Nat
  deriving Repr, DecidableEq

def runEvents (cfg : Config) (st : BreakerSnapshot) (evs : List BreakerEvent) : RunAcc :=
  match evs with
  | [] =>
      { state := st
        decisions := []
        allowedCount := 0
        rejectedCount := 0
        tripCount := 0
        recoveryCount := 0 }
  | ev :: rest =>
      let res := step cfg st ev
      let tail := runEvents cfg res.nextState rest
      { state := tail.state
        decisions := res.decision :: tail.decisions
        allowedCount := (if res.decision.allowed then 1 else 0) + tail.allowedCount
        rejectedCount := (if res.decision.allowed then 0 else 1) + tail.rejectedCount
        tripCount := (if res.tripped then 1 else 0) + tail.tripCount
        recoveryCount := (if res.recovered then 1 else 0) + tail.recoveryCount }

def evaluate (input : SpecInput) : SpecOutput :=
  let acc := runEvents input.config initState input.events
  { finalState := acc.state
    decisions := acc.decisions
    allowedCount := acc.allowedCount
    rejectedCount := acc.rejectedCount
    tripCount := acc.tripCount
    recoveryCount := acc.recoveryCount }

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["config", "events"] j
  let cfgJson ← OracleWire.getObjField "payload" "config" j
  OracleWire.checkExactKeys "config"
    ["failureThreshold", "openTimeoutMs", "halfOpenSuccesses"] cfgJson
  let eventsJson ← OracleWire.getObjField "payload" "events" j
  let eventElems ← OracleWire.getArrElems "events" eventsJson
  for (item, idx) in eventElems.zipIdx do
    let ctx := s!"events[{idx}]"
    OracleWire.checkExactKeys ctx ["kind", "timestampMs"] item
    OracleWire.requireStrField ctx "kind" item
  let input ← Lean.fromJson? (α := SpecInput) j
  OracleWire.checkSafeNat "config.failureThreshold" input.config.failureThreshold
  OracleWire.checkSafeNat "config.openTimeoutMs" input.config.openTimeoutMs
  OracleWire.checkSafeNat "config.halfOpenSuccesses" input.config.halfOpenSuccesses
  for ev in input.events do
    OracleWire.checkSafeNat "event.timestampMs" ev.timestampMs
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { config := { failureThreshold := 2, openTimeoutMs := 50, halfOpenSuccesses := 3 }
        events :=
          [ { kind := EventKind.probe, timestampMs := 10 }
          , { kind := EventKind.failure, timestampMs := 20 }
          , { kind := EventKind.failure, timestampMs := 35 }
          , { kind := EventKind.probe, timestampMs := 84 }
          , { kind := EventKind.success, timestampMs := 84 }
          , { kind := EventKind.probe, timestampMs := 85 }
          , { kind := EventKind.success, timestampMs := 90 }
          , { kind := EventKind.failure, timestampMs := 97 }
          , { kind := EventKind.probe, timestampMs := 147 }
          , { kind := EventKind.success, timestampMs := 150 }
          , { kind := EventKind.success, timestampMs := 160 }
          , { kind := EventKind.success, timestampMs := 170 } ] } =
      { finalState :=
          { state := BreakerState.closed
            consecutiveFailures := 0
            halfOpenSuccesses := 0
            openedAtMs := 0
            lastTimestampMs := 170 }
        decisions :=
          [ { kind := EventKind.probe, effectiveTimeMs := 10, allowed := true, stateAfter := BreakerState.closed, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.failure, effectiveTimeMs := 20, allowed := true, stateAfter := BreakerState.closed, consecutiveFailures := 1, halfOpenSuccesses := 0 }
          , { kind := EventKind.failure, effectiveTimeMs := 35, allowed := true, stateAfter := BreakerState.open, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.probe, effectiveTimeMs := 84, allowed := false, stateAfter := BreakerState.open, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.success, effectiveTimeMs := 84, allowed := false, stateAfter := BreakerState.open, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.probe, effectiveTimeMs := 85, allowed := true, stateAfter := BreakerState.halfOpen, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.success, effectiveTimeMs := 90, allowed := true, stateAfter := BreakerState.halfOpen, consecutiveFailures := 0, halfOpenSuccesses := 1 }
          , { kind := EventKind.failure, effectiveTimeMs := 97, allowed := true, stateAfter := BreakerState.open, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.probe, effectiveTimeMs := 147, allowed := true, stateAfter := BreakerState.halfOpen, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.success, effectiveTimeMs := 150, allowed := true, stateAfter := BreakerState.halfOpen, consecutiveFailures := 0, halfOpenSuccesses := 1 }
          , { kind := EventKind.success, effectiveTimeMs := 160, allowed := true, stateAfter := BreakerState.halfOpen, consecutiveFailures := 0, halfOpenSuccesses := 2 }
          , { kind := EventKind.success, effectiveTimeMs := 170, allowed := true, stateAfter := BreakerState.closed, consecutiveFailures := 0, halfOpenSuccesses := 0 } ]
        allowedCount := 10
        rejectedCount := 2
        tripCount := 2
        recoveryCount := 1 } := by
  decide

example :
    evaluate
      { config := { failureThreshold := 0, openTimeoutMs := 25, halfOpenSuccesses := 0 }
        events :=
          [ { kind := EventKind.failure, timestampMs := 100 }
          , { kind := EventKind.probe, timestampMs := 60 }
          , { kind := EventKind.success, timestampMs := 125 } ] } =
      { finalState :=
          { state := BreakerState.closed
            consecutiveFailures := 0
            halfOpenSuccesses := 0
            openedAtMs := 0
            lastTimestampMs := 125 }
        decisions :=
          [ { kind := EventKind.failure, effectiveTimeMs := 100, allowed := true, stateAfter := BreakerState.open, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.probe, effectiveTimeMs := 100, allowed := false, stateAfter := BreakerState.open, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.success, effectiveTimeMs := 125, allowed := true, stateAfter := BreakerState.closed, consecutiveFailures := 0, halfOpenSuccesses := 0 } ]
        allowedCount := 2
        rejectedCount := 1
        tripCount := 1
        recoveryCount := 1 } := by
  decide

example :
    evaluate
      { config := { failureThreshold := 3, openTimeoutMs := 100, halfOpenSuccesses := 2 }
        events :=
          [ { kind := EventKind.failure, timestampMs := 9007199254740990 }
          , { kind := EventKind.failure, timestampMs := 9007199254740990 }
          , { kind := EventKind.success, timestampMs := 9007199254740990 }
          , { kind := EventKind.failure, timestampMs := 9007199254740991 }
          , { kind := EventKind.failure, timestampMs := 9007199254740991 }
          , { kind := EventKind.failure, timestampMs := 9007199254740991 }
          , { kind := EventKind.probe, timestampMs := 9007199254740991 } ] } =
      { finalState :=
          { state := BreakerState.open
            consecutiveFailures := 0
            halfOpenSuccesses := 0
            openedAtMs := 9007199254740991
            lastTimestampMs := 9007199254740991 }
        decisions :=
          [ { kind := EventKind.failure, effectiveTimeMs := 9007199254740990, allowed := true, stateAfter := BreakerState.closed, consecutiveFailures := 1, halfOpenSuccesses := 0 }
          , { kind := EventKind.failure, effectiveTimeMs := 9007199254740990, allowed := true, stateAfter := BreakerState.closed, consecutiveFailures := 2, halfOpenSuccesses := 0 }
          , { kind := EventKind.success, effectiveTimeMs := 9007199254740990, allowed := true, stateAfter := BreakerState.closed, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.failure, effectiveTimeMs := 9007199254740991, allowed := true, stateAfter := BreakerState.closed, consecutiveFailures := 1, halfOpenSuccesses := 0 }
          , { kind := EventKind.failure, effectiveTimeMs := 9007199254740991, allowed := true, stateAfter := BreakerState.closed, consecutiveFailures := 2, halfOpenSuccesses := 0 }
          , { kind := EventKind.failure, effectiveTimeMs := 9007199254740991, allowed := true, stateAfter := BreakerState.open, consecutiveFailures := 0, halfOpenSuccesses := 0 }
          , { kind := EventKind.probe, effectiveTimeMs := 9007199254740991, allowed := false, stateAfter := BreakerState.open, consecutiveFailures := 0, halfOpenSuccesses := 0 } ]
        allowedCount := 6
        rejectedCount := 1
        tripCount := 1
        recoveryCount := 0 } := by
  decide

example :
    evaluate
      { config := { failureThreshold := 3, openTimeoutMs := 40, halfOpenSuccesses := 2 }
        events := [] } =
      { finalState := initState
        decisions := []
        allowedCount := 0
        rejectedCount := 0
        tripCount := 0
        recoveryCount := 0 } := by
  decide

private def stateValid (cfg : Config) (st : BreakerSnapshot) : Prop :=
  (st.state = BreakerState.closed →
    st.consecutiveFailures < effFailureThreshold cfg ∧
    st.halfOpenSuccesses = 0 ∧
    st.openedAtMs = 0) ∧
  (st.state = BreakerState.halfOpen →
    st.consecutiveFailures = 0 ∧
    st.halfOpenSuccesses < effHalfOpenSuccesses cfg ∧
    st.openedAtMs = 0) ∧
  (st.state = BreakerState.open →
    st.consecutiveFailures = 0 ∧
    st.halfOpenSuccesses = 0)

private theorem initState_valid (cfg : Config) : stateValid cfg initState := by
  simp [stateValid, initState, effFailureThreshold, Nat.max_def]
  split <;> omega

private theorem advanceCooldown_valid (cfg : Config) (st : BreakerSnapshot) (nowMs : Nat)
    (h : stateValid cfg st) :
    stateValid cfg (advanceCooldown cfg st nowMs) := by
  rcases h with ⟨hc, hh, ho⟩
  unfold advanceCooldown
  cases hs : st.state
  · simp [stateValid, hs] at hc ⊢
    exact hc
  · dsimp only
    split
    · simp [stateValid, effHalfOpenSuccesses, Nat.max_def]
      split <;> omega
    · simp [stateValid, ho hs]
  · simp [stateValid, hs] at hh ⊢
    exact hh

private theorem step_valid (cfg : Config) (st : BreakerSnapshot) (ev : BreakerEvent)
    (h : stateValid cfg st) :
    stateValid cfg (step cfg st ev).nextState := by
  have hpre := advanceCooldown_valid cfg st ev.timestampMs h
  rcases hpre with ⟨hc, hh, ho⟩
  unfold step
  dsimp only
  cases hs : (advanceCooldown cfg st ev.timestampMs).state
  · have hclosed := hc hs
    cases hk : ev.kind
    · simp [stateValid, hs, hclosed]
    · simp [stateValid, effFailureThreshold, Nat.max_def]
      split <;> omega
    · dsimp only
      split
      · simp [stateValid]
      · rename_i hnot
        simp [stateValid]
        omega
  · have hopen := ho hs
    simp [stateValid, hs, hopen]
  · have hho := hh hs
    cases hk : ev.kind
    · simp [stateValid, hs, hho]
    · dsimp only
      split
      · simp [stateValid, effFailureThreshold, Nat.max_def]
        split <;> omega
      · rename_i hnot
        simp [stateValid]
        omega
    · simp [stateValid]

private theorem runEvents_valid (cfg : Config) (st : BreakerSnapshot) (evs : List BreakerEvent)
    (h : stateValid cfg st) :
    stateValid cfg (runEvents cfg st evs).state := by
  induction evs generalizing st with
  | nil => simpa [runEvents] using h
  | cons ev rest ih =>
    simpa [runEvents] using ih (step cfg st ev).nextState (step_valid cfg st ev h)

private theorem advanceCooldown_clock_le (cfg : Config) (st : BreakerSnapshot) (nowMs : Nat) :
    st.lastTimestampMs ≤ (advanceCooldown cfg st nowMs).lastTimestampMs := by
  unfold advanceCooldown
  cases st.state
  · exact Nat.le_max_left _ _
  · dsimp only
    split <;> exact Nat.le_max_left _ _
  · exact Nat.le_max_left _ _

private theorem step_clock_monotonic_aux (cfg : Config) (st : BreakerSnapshot) (ev : BreakerEvent) :
    st.lastTimestampMs ≤ (step cfg st ev).nextState.lastTimestampMs := by
  have hpre := advanceCooldown_clock_le cfg st ev.timestampMs
  unfold step
  dsimp only
  cases (advanceCooldown cfg st ev.timestampMs).state
  · cases ev.kind
    · exact hpre
    · exact hpre
    · dsimp only
      split <;> exact hpre
  · exact hpre
  · cases ev.kind
    · exact hpre
    · dsimp only
      split <;> exact hpre
    · exact hpre

private theorem runEvents_clock_monotonic (cfg : Config) (st : BreakerSnapshot) (evs : List BreakerEvent) :
    st.lastTimestampMs ≤ (runEvents cfg st evs).state.lastTimestampMs := by
  induction evs generalizing st with
  | nil => simp [runEvents]
  | cons ev rest ih =>
    have h1 := step_clock_monotonic_aux cfg st ev
    have h2 := ih (step cfg st ev).nextState
    simp only [runEvents]
    omega

private theorem step_kind (cfg : Config) (st : BreakerSnapshot) (ev : BreakerEvent) :
    (step cfg st ev).decision.kind = ev.kind := by
  unfold step
  dsimp only
  cases (advanceCooldown cfg st ev.timestampMs).state
  · cases ev.kind <;> simp [mkDecision] <;> split <;> rfl
  · simp [mkDecision]
  · cases ev.kind <;> simp [mkDecision] <;> split <;> rfl

private theorem runEvents_accounting (cfg : Config) (st : BreakerSnapshot) (evs : List BreakerEvent) :
    let acc := runEvents cfg st evs
    acc.decisions.length = evs.length ∧
    acc.allowedCount + acc.rejectedCount = evs.length ∧
    acc.decisions.map Decision.kind = evs.map BreakerEvent.kind := by
  induction evs generalizing st with
  | nil => simp [runEvents]
  | cons ev rest ih =>
    have htail := ih (step cfg st ev).nextState
    simp only [runEvents, List.length_cons, List.map_cons, step_kind]
    refine ⟨?_, ?_, ?_⟩
    · exact congrArg Nat.succ htail.1
    · cases (step cfg st ev).decision.allowed <;> simp <;> omega
    · exact congrArg (ev.kind :: ·) htail.2.2

theorem initState_eq :
    initState =
      { state := BreakerState.closed
        consecutiveFailures := 0
        halfOpenSuccesses := 0
        openedAtMs := 0
        lastTimestampMs := 0 } :=
  rfl

theorem advanceCooldown_before_timeout (cfg : Config) (st : BreakerSnapshot) (nowMs : Nat)
    (hopen : st.state = BreakerState.open)
    (hwait : Nat.max st.lastTimestampMs nowMs < st.openedAtMs + cfg.openTimeoutMs) :
    advanceCooldown cfg st nowMs = { st with lastTimestampMs := Nat.max st.lastTimestampMs nowMs } := by
  have hnot : ¬ st.openedAtMs + cfg.openTimeoutMs ≤ Nat.max st.lastTimestampMs nowMs :=
    Nat.not_le_of_gt hwait
  simp [advanceCooldown, hopen, hnot]

theorem advanceCooldown_at_timeout (cfg : Config) (st : BreakerSnapshot) (nowMs : Nat)
    (hopen : st.state = BreakerState.open)
    (hready : st.openedAtMs + cfg.openTimeoutMs ≤ Nat.max st.lastTimestampMs nowMs) :
    advanceCooldown cfg st nowMs =
      { state := BreakerState.halfOpen
        consecutiveFailures := 0
        halfOpenSuccesses := 0
        openedAtMs := 0
        lastTimestampMs := Nat.max st.lastTimestampMs nowMs } := by
  simp [advanceCooldown, hopen, hready]

theorem step_open_blocked (cfg : Config) (st : BreakerSnapshot) (ev : BreakerEvent)
    (hopen : st.state = BreakerState.open)
    (hwait : Nat.max st.lastTimestampMs ev.timestampMs < st.openedAtMs + cfg.openTimeoutMs) :
    let res := step cfg st ev
    res.decision.allowed = false ∧
    res.nextState.state = BreakerState.open ∧
    res.nextState.openedAtMs = st.openedAtMs ∧
    res.tripped = false ∧
    res.recovered = false := by
  have hadv := advanceCooldown_before_timeout cfg st ev.timestampMs hopen hwait
  simp [step, mkDecision, hadv, hopen]

theorem step_closed_failure_trips (cfg : Config) (st : BreakerSnapshot) (ev : BreakerEvent)
    (hclosed : st.state = BreakerState.closed)
    (hfail : ev.kind = EventKind.failure)
    (htrip : effFailureThreshold cfg ≤ st.consecutiveFailures + 1) :
    let res := step cfg st ev
    res.decision.allowed = true ∧
    res.nextState.state = BreakerState.open ∧
    res.nextState.openedAtMs = Nat.max st.lastTimestampMs ev.timestampMs ∧
    res.tripped = true := by
  simp [step, advanceCooldown, mkDecision, hclosed, hfail, htrip]

theorem step_halfOpen_success_recovers (cfg : Config) (st : BreakerSnapshot) (ev : BreakerEvent)
    (hho : st.state = BreakerState.halfOpen)
    (hsucc : ev.kind = EventKind.success)
    (hrec : effHalfOpenSuccesses cfg ≤ st.halfOpenSuccesses + 1) :
    let res := step cfg st ev
    res.decision.allowed = true ∧
    res.nextState.state = BreakerState.closed ∧
    res.nextState.consecutiveFailures = 0 ∧
    res.nextState.halfOpenSuccesses = 0 ∧
    res.recovered = true := by
  simp [step, advanceCooldown, mkDecision, hho, hsucc, hrec]

theorem step_halfOpen_failure_trips (cfg : Config) (st : BreakerSnapshot) (ev : BreakerEvent)
    (hho : st.state = BreakerState.halfOpen)
    (hfail : ev.kind = EventKind.failure) :
    let res := step cfg st ev
    res.decision.allowed = true ∧
    res.nextState.state = BreakerState.open ∧
    res.nextState.openedAtMs = Nat.max st.lastTimestampMs ev.timestampMs ∧
    res.tripped = true := by
  simp [step, advanceCooldown, mkDecision, hho, hfail]

theorem step_clock_monotonic (cfg : Config) (st : BreakerSnapshot) (ev : BreakerEvent) :
    st.lastTimestampMs ≤ (step cfg st ev).nextState.lastTimestampMs :=
  step_clock_monotonic_aux cfg st ev

theorem evaluate_clock_monotonic (cfg : Config) (st : BreakerSnapshot) (evs : List BreakerEvent) :
    st.lastTimestampMs ≤ (runEvents cfg st evs).state.lastTimestampMs :=
  runEvents_clock_monotonic cfg st evs

theorem evaluate_trace_accounting (input : SpecInput) :
    let out := evaluate input
    out.decisions.length = input.events.length ∧
    out.allowedCount + out.rejectedCount = input.events.length ∧
    out.decisions.map Decision.kind = input.events.map BreakerEvent.kind := by
  simpa [evaluate] using runEvents_accounting input.config initState input.events

theorem evaluate_state_invariants (input : SpecInput) :
    let fs := (evaluate input).finalState
    (fs.state = BreakerState.closed →
      fs.consecutiveFailures < effFailureThreshold input.config ∧
      fs.halfOpenSuccesses = 0 ∧
      fs.openedAtMs = 0) ∧
    (fs.state = BreakerState.halfOpen →
      fs.consecutiveFailures = 0 ∧
      fs.halfOpenSuccesses < effHalfOpenSuccesses input.config ∧
      fs.openedAtMs = 0) ∧
    (fs.state = BreakerState.open →
      fs.consecutiveFailures = 0 ∧
      fs.halfOpenSuccesses = 0) := by
  simpa [evaluate, stateValid] using
    runEvents_valid input.config initState input.events (initState_valid input.config)

end Specs.CircuitBreaker
