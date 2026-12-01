import Lean.Data.Json
import Specs.OracleWire

namespace Specs.LamportClock

open Lean (FromJson ToJson)

inductive EventKind where
  | local
  | send
  | recv
  deriving Repr, DecidableEq, FromJson, ToJson

structure ClockEvent where
  nodeIdx : Nat
  kind : EventKind
  remoteClock : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive EventStatus where
  | applied
  | invalidNode
  | overflow
  deriving Repr, DecidableEq, FromJson, ToJson

structure EventTrace where
  nodeIdx : Nat
  kind : EventKind
  remoteClock : Nat
  status : EventStatus
  prevClock : Nat
  nextClock : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  initialClocks : List Nat
  events : List ClockEvent
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalClocks : List Nat
  traces : List EventTrace
  appliedCount : Nat
  invalidNodeCount : Nat
  overflowCount : Nat
  maxClock : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def eventBase (prev : Nat) (ev : ClockEvent) : Nat :=
  match ev.kind with
  | .local => prev
  | .send => prev
  | .recv => Nat.max prev ev.remoteClock

def step (clocks : List Nat) (ev : ClockEvent) : List Nat × EventTrace :=
  match clocks[ev.nodeIdx]? with
  | none =>
      ( clocks
      , { nodeIdx := ev.nodeIdx
          kind := ev.kind
          remoteClock := ev.remoteClock
          status := EventStatus.invalidNode
          prevClock := 0
          nextClock := 0 } )
  | some prev =>
      let base := eventBase prev ev
      if base < OracleWire.maxSafeInt then
        let next := base + 1
        ( clocks.set ev.nodeIdx next
        , { nodeIdx := ev.nodeIdx
            kind := ev.kind
            remoteClock := ev.remoteClock
            status := EventStatus.applied
            prevClock := prev
            nextClock := next } )
      else
        ( clocks
        , { nodeIdx := ev.nodeIdx
            kind := ev.kind
            remoteClock := ev.remoteClock
            status := EventStatus.overflow
            prevClock := prev
            nextClock := prev } )

def runEvents (clocks : List Nat) : List ClockEvent → List Nat × List EventTrace
  | [] => (clocks, [])
  | ev :: rest =>
      let (clocks', tr) := step clocks ev
      let (finalClocks, trs) := runEvents clocks' rest
      (finalClocks, tr :: trs)

def countStatus (target : EventStatus) (traces : List EventTrace) : Nat :=
  (traces.filter (fun tr => decide (tr.status = target))).length

def maxClockVal (clocks : List Nat) : Nat :=
  clocks.foldl Nat.max 0

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalClocks, traces) := runEvents input.initialClocks input.events
  { finalClocks := finalClocks
    traces := traces
    appliedCount := countStatus EventStatus.applied traces
    invalidNodeCount := countStatus EventStatus.invalidNode traces
    overflowCount := countStatus EventStatus.overflow traces
    maxClock := maxClockVal finalClocks }

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["initialClocks", "events"] j
  let clocksJson ← OracleWire.getObjField "payload" "initialClocks" j
  let clockElems ← OracleWire.getArrElems "payload.initialClocks" clocksJson
  for (cJson, idx) in clockElems.zipIdx do
    let cVal ← Lean.fromJson? (α := Nat) cJson
    OracleWire.checkSafeNat s!"initialClocks[{idx}]" cVal
  let eventsJson ← OracleWire.getObjField "payload" "events" j
  let eventElems ← OracleWire.getArrElems "payload.events" eventsJson
  for (evJson, idx) in eventElems.zipIdx do
    let ctx := s!"events[{idx}]"
    OracleWire.checkExactKeys ctx ["nodeIdx", "kind", "remoteClock"] evJson
    OracleWire.requireStrField ctx "kind" evJson
    let nodeIdxJson ← OracleWire.getObjField ctx "nodeIdx" evJson
    let nodeIdx ← Lean.fromJson? (α := Nat) nodeIdxJson
    OracleWire.checkSafeNat s!"{ctx}.nodeIdx" nodeIdx
    let remoteJson ← OracleWire.getObjField ctx "remoteClock" evJson
    let remoteVal ← Lean.fromJson? (α := Nat) remoteJson
    OracleWire.checkSafeNat s!"{ctx}.remoteClock" remoteVal
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { initialClocks := [0, 5, 2]
        events :=
          [ { nodeIdx := 0, kind := .local, remoteClock := 99 }
          , { nodeIdx := 0, kind := .send, remoteClock := 40 }
          , { nodeIdx := 1, kind := .recv, remoteClock := 2 }
          , { nodeIdx := 2, kind := .recv, remoteClock := 10 } ] } =
      { finalClocks := [2, 6, 11]
        traces :=
          [ { nodeIdx := 0, kind := .local, remoteClock := 99, status := .applied, prevClock := 0, nextClock := 1 }
          , { nodeIdx := 0, kind := .send, remoteClock := 40, status := .applied, prevClock := 1, nextClock := 2 }
          , { nodeIdx := 1, kind := .recv, remoteClock := 2, status := .applied, prevClock := 5, nextClock := 6 }
          , { nodeIdx := 2, kind := .recv, remoteClock := 10, status := .applied, prevClock := 2, nextClock := 11 } ]
        appliedCount := 4
        invalidNodeCount := 0
        overflowCount := 0
        maxClock := 11 } := by
  decide

example :
    evaluate
      { initialClocks := [9007199254740991, 3]
        events :=
          [ { nodeIdx := 0, kind := .local, remoteClock := 0 }
          , { nodeIdx := 1, kind := .recv, remoteClock := 9007199254740991 }
          , { nodeIdx := 2, kind := .send, remoteClock := 0 } ] } =
      { finalClocks := [9007199254740991, 3]
        traces :=
          [ { nodeIdx := 0, kind := .local, remoteClock := 0, status := .overflow, prevClock := 9007199254740991, nextClock := 9007199254740991 }
          , { nodeIdx := 1, kind := .recv, remoteClock := 9007199254740991, status := .overflow, prevClock := 3, nextClock := 3 }
          , { nodeIdx := 2, kind := .send, remoteClock := 0, status := .invalidNode, prevClock := 0, nextClock := 0 } ]
        appliedCount := 0
        invalidNodeCount := 1
        overflowCount := 2
        maxClock := 9007199254740991 } := by
  decide

example :
    evaluate
      { initialClocks := []
        events := [ { nodeIdx := 0, kind := .local, remoteClock := 0 } ] } =
      { finalClocks := []
        traces :=
          [ { nodeIdx := 0, kind := .local, remoteClock := 0, status := .invalidNode, prevClock := 0, nextClock := 0 } ]
        appliedCount := 0
        invalidNodeCount := 1
        overflowCount := 0
        maxClock := 0 } := by
  decide

theorem evaluate_empty_events (clocks : List Nat) :
    (evaluate { initialClocks := clocks, events := [] }).finalClocks = clocks ∧
      (evaluate { initialClocks := clocks, events := [] }).traces = [] :=
  ⟨rfl, rfl⟩

theorem step_local_or_send_applied (clocks : List Nat) (ev : ClockEvent) (prev : Nat)
    (hget : clocks[ev.nodeIdx]? = some prev)
    (hkind : ev.kind = EventKind.local ∨ ev.kind = EventKind.send)
    (hbound : prev < OracleWire.maxSafeInt) :
    (step clocks ev).2.status = EventStatus.applied ∧
      (step clocks ev).2.nextClock = prev + 1 ∧
      prev < (step clocks ev).2.nextClock := by
  rcases hkind with hk | hk <;> simp [step, eventBase, hget, hk, hbound]

theorem step_recv_applied (clocks : List Nat) (ev : ClockEvent) (prev : Nat)
    (hget : clocks[ev.nodeIdx]? = some prev)
    (hkind : ev.kind = EventKind.recv)
    (hbound : Nat.max prev ev.remoteClock < OracleWire.maxSafeInt) :
    (step clocks ev).2.status = EventStatus.applied ∧
      (step clocks ev).2.nextClock = Nat.max prev ev.remoteClock + 1 ∧
      prev < (step clocks ev).2.nextClock ∧
      ev.remoteClock < (step clocks ev).2.nextClock := by
  simp [step, eventBase, hget, hkind, hbound]
  exact ⟨Nat.lt_succ_of_le (Nat.le_max_left _ _), Nat.lt_succ_of_le (Nat.le_max_right _ _)⟩

theorem step_applied_strictly_monotonic (clocks : List Nat) (ev : ClockEvent)
    (happlied : (step clocks ev).2.status = EventStatus.applied) :
    (step clocks ev).2.prevClock < (step clocks ev).2.nextClock ∧
      (ev.kind = EventKind.recv → ev.remoteClock < (step clocks ev).2.nextClock) := by
  unfold step at *
  cases hget : clocks[ev.nodeIdx]? with
  | none => simp [hget] at happlied
  | some prev =>
      simp only [hget] at *
      split at happlied
      · rename_i hbound
        simp only [hbound, ite_true]
        cases hk : ev.kind
        · simp [eventBase, hk]
        · simp [eventBase, hk]
        · simp [eventBase, hk]
          exact ⟨Nat.lt_succ_of_le (Nat.le_max_left _ _), Nat.lt_succ_of_le (Nat.le_max_right _ _)⟩
      · simp at happlied

theorem step_invalid_node_noop (clocks : List Nat) (ev : ClockEvent)
    (hoob : clocks.length ≤ ev.nodeIdx) :
    (step clocks ev).1 = clocks ∧
      (step clocks ev).2.status = EventStatus.invalidNode := by
  have hnone : clocks[ev.nodeIdx]? = none := List.getElem?_eq_none hoob
  simp [step, hnone]

private theorem prev_le_eventBase (prev : Nat) (ev : ClockEvent) : prev ≤ eventBase prev ev := by
  unfold eventBase
  cases ev.kind
  · exact Nat.le_refl prev
  · exact Nat.le_refl prev
  · exact Nat.le_max_left prev ev.remoteClock

private theorem step_length (clocks : List Nat) (ev : ClockEvent) :
    (step clocks ev).1.length = clocks.length := by
  unfold step
  cases clocks[ev.nodeIdx]? with
  | none => rfl
  | some prev =>
      dsimp only
      split <;> simp

private theorem step_pointwise_le (clocks : List Nat) (ev : ClockEvent) (i v : Nat)
    (hget : clocks[i]? = some v) :
    ∃ (v' : Nat), (step clocks ev).1[i]? = some v' ∧ v ≤ v' := by
  unfold step
  cases hnode : clocks[ev.nodeIdx]? with
  | none =>
      exact ⟨v, hget, Nat.le_refl v⟩
  | some prev =>
      dsimp only
      split
      · by_cases heq : ev.nodeIdx = i
        · subst heq
          have hv : prev = v := by
            simpa [hget] using hnode.symm
          subst hv
          have hi : ev.nodeIdx < clocks.length := by
            cases Nat.lt_or_ge ev.nodeIdx clocks.length with
            | inl hlt => exact hlt
            | inr hge =>
                have hnone := List.getElem?_eq_none hge
                rw [hnone] at hget
                contradiction
          refine ⟨eventBase prev ev + 1, ?_, ?_⟩
          · simp [List.getElem?_set_self hi]
          · exact Nat.le_trans (prev_le_eventBase prev ev) (Nat.le_succ _)
        · refine ⟨v, ?_, Nat.le_refl v⟩
          rw [List.getElem?_set_ne heq]
          exact hget
      · exact ⟨v, hget, Nat.le_refl v⟩

private theorem runEvents_length_and_monotonic (clocks : List Nat) (evs : List ClockEvent) :
    (runEvents clocks evs).1.length = clocks.length ∧
      (∀ (i v : Nat), clocks[i]? = some v → ∃ (v' : Nat), (runEvents clocks evs).1[i]? = some v' ∧ v ≤ v') := by
  induction evs generalizing clocks with
  | nil =>
      refine ⟨rfl, ?_⟩
      intro i v hget
      exact ⟨v, hget, Nat.le_refl v⟩
  | cons ev rest ih =>
      have hstep_len := step_length clocks ev
      have ⟨hih_len, hih_mono⟩ := ih (step clocks ev).1
      refine ⟨by simpa [runEvents, hstep_len] using hih_len, ?_⟩
      intro i v hget
      have ⟨v1, hv1, hle1⟩ := step_pointwise_le clocks ev i v hget
      have ⟨v2, hv2, hle2⟩ := hih_mono i v1 hv1
      exact ⟨v2, hv2, Nat.le_trans hle1 hle2⟩

theorem evaluate_clocks_length_and_monotonic (input : SpecInput) :
    (evaluate input).finalClocks.length = input.initialClocks.length ∧
      (∀ (i v : Nat), input.initialClocks[i]? = some v →
        ∃ (v' : Nat), (evaluate input).finalClocks[i]? = some v' ∧ v ≤ v') := by
  simpa [evaluate] using runEvents_length_and_monotonic input.initialClocks input.events

private theorem countStatus_sum (traces : List EventTrace) :
    countStatus EventStatus.applied traces + countStatus EventStatus.invalidNode traces +
        countStatus EventStatus.overflow traces =
      traces.length := by
  induction traces with
  | nil => rfl
  | cons tr ts ih =>
      cases h : tr.status <;> simp [countStatus, h] at ih ⊢ <;> omega

private theorem runEvents_traces_length (clocks : List Nat) (evs : List ClockEvent) :
    (runEvents clocks evs).2.length = evs.length := by
  induction evs generalizing clocks with
  | nil => rfl
  | cons ev rest ih =>
      simp [runEvents, ih]

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).traces.length = input.events.length ∧
      (evaluate input).appliedCount + (evaluate input).invalidNodeCount +
          (evaluate input).overflowCount =
        input.events.length := by
  have hlen : (evaluate input).traces.length = input.events.length := by
    simpa [evaluate] using runEvents_traces_length input.initialClocks input.events
  refine ⟨hlen, ?_⟩
  simpa [evaluate, ← hlen] using countStatus_sum (evaluate input).traces

private theorem mem_set_le {xs : List Nat} {idx val bound : Nat}
    (hxs : ∀ c ∈ xs, c ≤ bound) (hval : val ≤ bound) :
    ∀ c ∈ xs.set idx val, c ≤ bound := by
  induction xs generalizing idx with
  | nil =>
      intro c hc
      simp [List.set] at hc
  | cons x xs ih =>
      cases idx with
      | zero =>
          intro c hc
          simp [List.set] at hc
          rcases hc with rfl | hc_xs
          · exact hval
          · exact hxs c (List.mem_cons_of_mem x hc_xs)
      | succ k =>
          intro c hc
          simp [List.set] at hc
          rcases hc with rfl | hc_set
          · exact hxs c List.mem_cons_self
          · exact ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) c hc_set

private theorem step_safe_int_bound (clocks : List Nat) (ev : ClockEvent)
    (hclocks : ∀ c ∈ clocks, c ≤ OracleWire.maxSafeInt) :
    ∀ c ∈ (step clocks ev).1, c ≤ OracleWire.maxSafeInt := by
  unfold step
  cases clocks[ev.nodeIdx]? with
  | none => exact hclocks
  | some prev =>
      dsimp only
      split
      · rename_i hbound
        exact mem_set_le hclocks (by omega)
      · exact hclocks

private theorem runEvents_safe_int_bound (clocks : List Nat) (evs : List ClockEvent)
    (hclocks : ∀ c ∈ clocks, c ≤ OracleWire.maxSafeInt) :
    ∀ c ∈ (runEvents clocks evs).1, c ≤ OracleWire.maxSafeInt := by
  induction evs generalizing clocks with
  | nil => exact hclocks
  | cons ev rest ih =>
      exact ih (step clocks ev).1 (step_safe_int_bound clocks ev hclocks)

private theorem foldl_max_le (xs : List Nat) (init bound : Nat)
    (hinit : init ≤ bound) (hxs : ∀ c ∈ xs, c ≤ bound) :
    xs.foldl Nat.max init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      apply ih
      · have hx : x ≤ bound := hxs x List.mem_cons_self
        exact Nat.max_le.mpr ⟨hinit, hx⟩
      · intro y hy
        exact hxs y (List.mem_cons_of_mem x hy)

theorem evaluate_safe_int_bound (input : SpecInput)
    (hinit : ∀ c ∈ input.initialClocks, c ≤ OracleWire.maxSafeInt) :
    (∀ c ∈ (evaluate input).finalClocks, c ≤ OracleWire.maxSafeInt) ∧
      (evaluate input).maxClock ≤ OracleWire.maxSafeInt := by
  have hfinal : ∀ c ∈ (evaluate input).finalClocks, c ≤ OracleWire.maxSafeInt := by
    simpa [evaluate] using runEvents_safe_int_bound input.initialClocks input.events hinit
  refine ⟨hfinal, ?_⟩
  exact foldl_max_le (evaluate input).finalClocks 0 OracleWire.maxSafeInt (Nat.zero_le _) hfinal

end Specs.LamportClock
