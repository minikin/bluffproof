import Lean.Data.Json
import Specs.OracleWire

namespace Specs.AimdBackoff

open Lean (FromJson ToJson)

inductive EventKind where
  | ack
  | loss
  deriving Repr, DecidableEq, FromJson, ToJson

structure Config where
  minCwnd : Nat
  maxCwnd : Nat
  initSsthresh : Nat
  baseBackoffMs : Nat
  maxBackoffMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure AimdEvent where
  kind : EventKind
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  config : Config
  events : List AimdEvent
  deriving Repr, DecidableEq, FromJson, ToJson

structure AimdState where
  cwnd : Nat
  ssthresh : Nat
  retryCount : Nat
  backoffMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure StepSnapshot where
  kind : EventKind
  cwnd : Nat
  ssthresh : Nat
  retryCount : Nat
  backoffMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : AimdState
  steps : List StepSnapshot
  ackCount : Nat
  lossCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def loCwnd (cfg : Config) : Nat :=
  Nat.min cfg.minCwnd cfg.maxCwnd

def loBackoff (cfg : Config) : Nat :=
  Nat.min cfg.baseBackoffMs cfg.maxBackoffMs

def initState (cfg : Config) : AimdState :=
  { cwnd := loCwnd cfg
    ssthresh := cfg.initSsthresh
    retryCount := 0
    backoffMs := 0 }

def stepState (cfg : Config) (st : AimdState) (ev : AimdEvent) : AimdState :=
  match ev.kind with
  | EventKind.ack =>
      let nextCwnd :=
        if st.cwnd < st.ssthresh then
          let doubled := if st.cwnd = 0 then 1 else st.cwnd * 2
          Nat.min cfg.maxCwnd (Nat.min st.ssthresh doubled)
        else
          Nat.min cfg.maxCwnd (st.cwnd + 1)
      { cwnd := nextCwnd
        ssthresh := st.ssthresh
        retryCount := 0
        backoffMs := 0 }
  | EventKind.loss =>
      let nextSsthresh := Nat.max (loCwnd cfg) (st.cwnd / 2)
      let nextBackoff :=
        if st.retryCount = 0 then
          loBackoff cfg
        else
          Nat.min cfg.maxBackoffMs (st.backoffMs * 2)
      { cwnd := loCwnd cfg
        ssthresh := nextSsthresh
        retryCount := st.retryCount + 1
        backoffMs := nextBackoff }

def mkSnapshot (kind : EventKind) (st : AimdState) : StepSnapshot :=
  { kind := kind
    cwnd := st.cwnd
    ssthresh := st.ssthresh
    retryCount := st.retryCount
    backoffMs := st.backoffMs }

structure RunAcc where
  state : AimdState
  steps : List StepSnapshot
  ackCount : Nat
  lossCount : Nat
  deriving Repr, DecidableEq

def runEvents (cfg : Config) (st : AimdState) (evs : List AimdEvent) : RunAcc :=
  match evs with
  | [] =>
      { state := st
        steps := []
        ackCount := 0
        lossCount := 0 }
  | ev :: rest =>
      let st' := stepState cfg st ev
      let snap := mkSnapshot ev.kind st'
      let tail := runEvents cfg st' rest
      { state := tail.state
        steps := snap :: tail.steps
        ackCount := (match ev.kind with | EventKind.ack => 1 | EventKind.loss => 0) + tail.ackCount
        lossCount := (match ev.kind with | EventKind.ack => 0 | EventKind.loss => 1) + tail.lossCount }

def evaluate (input : SpecInput) : SpecOutput :=
  let acc := runEvents input.config (initState input.config) input.events
  { finalState := acc.state
    steps := acc.steps
    ackCount := acc.ackCount
    lossCount := acc.lossCount }

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["config", "events"] j
  let cfgJson ← OracleWire.getObjField "payload" "config" j
  OracleWire.checkExactKeys "config"
    ["minCwnd", "maxCwnd", "initSsthresh", "baseBackoffMs", "maxBackoffMs"] cfgJson
  let eventsJson ← OracleWire.getObjField "payload" "events" j
  let eventElems ← OracleWire.getArrElems "events" eventsJson
  for (item, idx) in eventElems.zipIdx do
    let ctx := s!"events[{idx}]"
    OracleWire.checkExactKeys ctx ["kind"] item
    OracleWire.requireStrField ctx "kind" item
  let input ← Lean.fromJson? (α := SpecInput) j
  OracleWire.checkSafeNat "config.minCwnd" input.config.minCwnd
  OracleWire.checkSafeNat "config.maxCwnd" input.config.maxCwnd
  OracleWire.checkSafeNat "config.initSsthresh" input.config.initSsthresh
  OracleWire.checkSafeNat "config.baseBackoffMs" input.config.baseBackoffMs
  OracleWire.checkSafeNat "config.maxBackoffMs" input.config.maxBackoffMs
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { config := { minCwnd := 2, maxCwnd := 12, initSsthresh := 7, baseBackoffMs := 100, maxBackoffMs := 350 }
        events :=
          [ { kind := EventKind.ack }
          , { kind := EventKind.ack }
          , { kind := EventKind.ack }
          , { kind := EventKind.ack }
          , { kind := EventKind.loss }
          , { kind := EventKind.loss }
          , { kind := EventKind.loss }
          , { kind := EventKind.ack } ] } =
      { finalState := { cwnd := 3, ssthresh := 2, retryCount := 0, backoffMs := 0 }
        steps :=
          [ { kind := EventKind.ack, cwnd := 4, ssthresh := 7, retryCount := 0, backoffMs := 0 }
          , { kind := EventKind.ack, cwnd := 7, ssthresh := 7, retryCount := 0, backoffMs := 0 }
          , { kind := EventKind.ack, cwnd := 8, ssthresh := 7, retryCount := 0, backoffMs := 0 }
          , { kind := EventKind.ack, cwnd := 9, ssthresh := 7, retryCount := 0, backoffMs := 0 }
          , { kind := EventKind.loss, cwnd := 2, ssthresh := 4, retryCount := 1, backoffMs := 100 }
          , { kind := EventKind.loss, cwnd := 2, ssthresh := 2, retryCount := 2, backoffMs := 200 }
          , { kind := EventKind.loss, cwnd := 2, ssthresh := 2, retryCount := 3, backoffMs := 350 }
          , { kind := EventKind.ack, cwnd := 3, ssthresh := 2, retryCount := 0, backoffMs := 0 } ]
        ackCount := 5
        lossCount := 3 } := by
  decide

example :
    evaluate
      { config := { minCwnd := 20, maxCwnd := 5, initSsthresh := 4, baseBackoffMs := 900, maxBackoffMs := 150 }
        events := [ { kind := EventKind.loss }, { kind := EventKind.ack } ] } =
      { finalState := { cwnd := 5, ssthresh := 5, retryCount := 0, backoffMs := 0 }
        steps :=
          [ { kind := EventKind.loss, cwnd := 5, ssthresh := 5, retryCount := 1, backoffMs := 150 }
          , { kind := EventKind.ack, cwnd := 5, ssthresh := 5, retryCount := 0, backoffMs := 0 } ]
        ackCount := 1
        lossCount := 1 } := by
  decide

example :
    evaluate
      { config := { minCwnd := 0, maxCwnd := 5, initSsthresh := 3, baseBackoffMs := 0, maxBackoffMs := 50 }
        events := [ { kind := EventKind.ack }, { kind := EventKind.loss }, { kind := EventKind.loss } ] } =
      { finalState := { cwnd := 0, ssthresh := 0, retryCount := 2, backoffMs := 0 }
        steps :=
          [ { kind := EventKind.ack, cwnd := 1, ssthresh := 3, retryCount := 0, backoffMs := 0 }
          , { kind := EventKind.loss, cwnd := 0, ssthresh := 0, retryCount := 1, backoffMs := 0 }
          , { kind := EventKind.loss, cwnd := 0, ssthresh := 0, retryCount := 2, backoffMs := 0 } ]
        ackCount := 1
        lossCount := 2 } := by
  decide

example :
    evaluate
      { config := { minCwnd := 3, maxCwnd := 9007199254740991, initSsthresh := 9007199254740991, baseBackoffMs := 5000000000000000, maxBackoffMs := 9007199254740991 }
        events := [ { kind := EventKind.loss }, { kind := EventKind.loss } ] } =
      { finalState := { cwnd := 3, ssthresh := 3, retryCount := 2, backoffMs := 9007199254740991 }
        steps :=
          [ { kind := EventKind.loss, cwnd := 3, ssthresh := 3, retryCount := 1, backoffMs := 5000000000000000 }
          , { kind := EventKind.loss, cwnd := 3, ssthresh := 3, retryCount := 2, backoffMs := 9007199254740991 } ]
        ackCount := 0
        lossCount := 2 } := by
  decide

private def stateValid (cfg : Config) (st : AimdState) : Prop :=
  loCwnd cfg ≤ st.cwnd ∧ st.cwnd ≤ cfg.maxCwnd ∧ st.backoffMs ≤ cfg.maxBackoffMs

private theorem loCwnd_le_max (cfg : Config) : loCwnd cfg ≤ cfg.maxCwnd :=
  Nat.min_le_right cfg.minCwnd cfg.maxCwnd

private theorem loBackoff_le_max (cfg : Config) : loBackoff cfg ≤ cfg.maxBackoffMs :=
  Nat.min_le_right cfg.baseBackoffMs cfg.maxBackoffMs

private theorem initState_valid (cfg : Config) : stateValid cfg (initState cfg) := by
  refine ⟨Nat.le_refl _, loCwnd_le_max cfg, Nat.zero_le _⟩

private theorem stepState_valid (cfg : Config) (st : AimdState) (ev : AimdEvent)
    (h : stateValid cfg st) :
    stateValid cfg (stepState cfg st ev) := by
  rcases h with ⟨hlo, hhi, _⟩
  have hloMax := loCwnd_le_max cfg
  unfold stepState
  cases hk : ev.kind
  · dsimp only
    split
    · rename_i hss
      refine ⟨?_, Nat.min_le_left _ _, Nat.zero_le _⟩
      simp only [Nat.le_min]
      refine ⟨hloMax, by omega, ?_⟩
      split <;> omega
    · refine ⟨?_, Nat.min_le_left _ _, Nat.zero_le _⟩
      simp only [Nat.le_min]
      exact ⟨hloMax, by omega⟩
  · dsimp only
    refine ⟨Nat.le_refl _, hloMax, ?_⟩
    split
    · exact loBackoff_le_max cfg
    · exact Nat.min_le_left _ _

private theorem runEvents_valid (cfg : Config) (st : AimdState) (evs : List AimdEvent)
    (h : stateValid cfg st) :
    stateValid cfg (runEvents cfg st evs).state := by
  induction evs generalizing st with
  | nil => simpa [runEvents] using h
  | cons ev rest ih =>
    simpa [runEvents] using ih (stepState cfg st ev) (stepState_valid cfg st ev h)

private theorem runEvents_accounting (cfg : Config) (st : AimdState) (evs : List AimdEvent) :
    let acc := runEvents cfg st evs
    acc.steps.length = evs.length ∧
    acc.ackCount + acc.lossCount = evs.length ∧
    acc.steps.map StepSnapshot.kind = evs.map AimdEvent.kind := by
  induction evs generalizing st with
  | nil => simp [runEvents]
  | cons ev rest ih =>
    have htail := ih (stepState cfg st ev)
    simp only [runEvents, mkSnapshot, List.length_cons, List.map_cons]
    refine ⟨congrArg Nat.succ htail.1, ?_, congrArg (ev.kind :: ·) htail.2.2⟩
    cases ev.kind <;> simp <;> omega

theorem initState_eq (cfg : Config) :
    initState cfg =
      { cwnd := loCwnd cfg
        ssthresh := cfg.initSsthresh
        retryCount := 0
        backoffMs := 0 } :=
  rfl

theorem step_ack_slowStart (cfg : Config) (st : AimdState) (ev : AimdEvent)
    (hack : ev.kind = EventKind.ack) (hss : st.cwnd < st.ssthresh) :
    stepState cfg st ev =
      { cwnd := Nat.min cfg.maxCwnd (Nat.min st.ssthresh (if st.cwnd = 0 then 1 else st.cwnd * 2))
        ssthresh := st.ssthresh
        retryCount := 0
        backoffMs := 0 } := by
  simp [stepState, hack, hss]

theorem step_ack_congestionAvoidance (cfg : Config) (st : AimdState) (ev : AimdEvent)
    (hack : ev.kind = EventKind.ack) (hca : st.ssthresh ≤ st.cwnd) :
    stepState cfg st ev =
      { cwnd := Nat.min cfg.maxCwnd (st.cwnd + 1)
        ssthresh := st.ssthresh
        retryCount := 0
        backoffMs := 0 } := by
  have hnot : ¬ st.cwnd < st.ssthresh := Nat.not_lt_of_ge hca
  simp [stepState, hack, hnot]

theorem step_loss_first (cfg : Config) (st : AimdState) (ev : AimdEvent)
    (hloss : ev.kind = EventKind.loss) (hzero : st.retryCount = 0) :
    stepState cfg st ev =
      { cwnd := loCwnd cfg
        ssthresh := Nat.max (loCwnd cfg) (st.cwnd / 2)
        retryCount := 1
        backoffMs := loBackoff cfg } := by
  simp [stepState, hloss, hzero]

theorem step_loss_retry (cfg : Config) (st : AimdState) (ev : AimdEvent)
    (hloss : ev.kind = EventKind.loss) (hnz : 0 < st.retryCount) :
    stepState cfg st ev =
      { cwnd := loCwnd cfg
        ssthresh := Nat.max (loCwnd cfg) (st.cwnd / 2)
        retryCount := st.retryCount + 1
        backoffMs := Nat.min cfg.maxBackoffMs (st.backoffMs * 2) } := by
  have hne : st.retryCount ≠ 0 := Nat.ne_of_gt hnz
  simp [stepState, hloss, hne]

theorem evaluate_cwnd_and_backoff_invariants (input : SpecInput) :
    let fs := (evaluate input).finalState
    loCwnd input.config ≤ fs.cwnd ∧
    fs.cwnd ≤ input.config.maxCwnd ∧
    fs.backoffMs ≤ input.config.maxBackoffMs := by
  simpa [evaluate, stateValid] using
    runEvents_valid input.config (initState input.config) input.events (initState_valid input.config)

theorem evaluate_trace_accounting (input : SpecInput) :
    let out := evaluate input
    out.steps.length = input.events.length ∧
    out.ackCount + out.lossCount = input.events.length ∧
    out.steps.map StepSnapshot.kind = input.events.map AimdEvent.kind := by
  simpa [evaluate] using runEvents_accounting input.config (initState input.config) input.events

end Specs.AimdBackoff
