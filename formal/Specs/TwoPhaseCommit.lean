import Lean.Data.Json
import Specs.OracleWire

namespace Specs.TwoPhaseCommit

open Lean (FromJson ToJson)

inductive Phase where
  | init
  | preparing
  | committed
  | aborted
  deriving Repr, DecidableEq, FromJson, ToJson

inductive EventKind where
  | startPrepare
  | voteYes
  | voteNo
  | timeout
  deriving Repr, DecidableEq, FromJson, ToJson

structure Event where
  kind : EventKind
  participantId : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure CoordinatorState where
  phase : Phase
  yesVoters : List Nat
  noVoters : List Nat
  timedOut : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure EventDecision where
  kind : EventKind
  participantId : Nat
  applied : Bool
  phaseAfter : Phase
  yesCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  participantCount : Nat
  events : List Event
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : CoordinatorState
  decisions : List EventDecision
  appliedCount : Nat
  ignoredCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def initState : CoordinatorState :=
  { phase := Phase.init
    yesVoters := []
    noVoters := []
    timedOut := false }

def step (participantCount : Nat) (st : CoordinatorState) (ev : Event) :
    CoordinatorState × EventDecision :=
  match st.phase with
  | Phase.committed =>
      ( st
      , { kind := ev.kind
          participantId := ev.participantId
          applied := false
          phaseAfter := Phase.committed
          yesCount := st.yesVoters.length } )
  | Phase.aborted =>
      ( st
      , { kind := ev.kind
          participantId := ev.participantId
          applied := false
          phaseAfter := Phase.aborted
          yesCount := st.yesVoters.length } )
  | Phase.init =>
      match ev.kind with
      | EventKind.startPrepare =>
          let st' : CoordinatorState := { st with phase := Phase.preparing }
          ( st'
          , { kind := ev.kind
              participantId := ev.participantId
              applied := true
              phaseAfter := Phase.preparing
              yesCount := st'.yesVoters.length } )
      | _ =>
          ( st
          , { kind := ev.kind
              participantId := ev.participantId
              applied := false
              phaseAfter := Phase.init
              yesCount := st.yesVoters.length } )
  | Phase.preparing =>
      match ev.kind with
      | EventKind.startPrepare =>
          ( st
          , { kind := ev.kind
              participantId := ev.participantId
              applied := false
              phaseAfter := Phase.preparing
              yesCount := st.yesVoters.length } )
      | EventKind.timeout =>
          let st' : CoordinatorState := { st with phase := Phase.aborted, timedOut := true }
          ( st'
          , { kind := ev.kind
              participantId := ev.participantId
              applied := true
              phaseAfter := Phase.aborted
              yesCount := st'.yesVoters.length } )
      | EventKind.voteNo =>
          if ev.participantId < participantCount then
            let newNo :=
              if ev.participantId ∈ st.noVoters then st.noVoters else st.noVoters ++ [ev.participantId]
            let st' : CoordinatorState := { st with phase := Phase.aborted, noVoters := newNo }
            ( st'
            , { kind := ev.kind
                participantId := ev.participantId
                applied := true
                phaseAfter := Phase.aborted
                yesCount := st'.yesVoters.length } )
          else
            ( st
            , { kind := ev.kind
                participantId := ev.participantId
                applied := false
                phaseAfter := Phase.preparing
                yesCount := st.yesVoters.length } )
      | EventKind.voteYes =>
          if ev.participantId < participantCount then
            if ev.participantId ∈ st.yesVoters then
              ( st
              , { kind := ev.kind
                  participantId := ev.participantId
                  applied := false
                  phaseAfter := Phase.preparing
                  yesCount := st.yesVoters.length } )
            else
              let newYes := st.yesVoters ++ [ev.participantId]
              let newPhase :=
                if newYes.length = participantCount then Phase.committed else Phase.preparing
              let st' : CoordinatorState := { st with phase := newPhase, yesVoters := newYes }
              ( st'
              , { kind := ev.kind
                  participantId := ev.participantId
                  applied := true
                  phaseAfter := newPhase
                  yesCount := newYes.length } )
          else
            ( st
            , { kind := ev.kind
                participantId := ev.participantId
                applied := false
                phaseAfter := Phase.preparing
                yesCount := st.yesVoters.length } )

def runSteps (participantCount : Nat) (st : CoordinatorState) :
    List Event → CoordinatorState × List EventDecision
  | [] => (st, [])
  | ev :: evs =>
      let (st', d) := step participantCount st ev
      let (finalSt, ds) := runSteps participantCount st' evs
      (finalSt, d :: ds)

def countApplied (decs : List EventDecision) : Nat :=
  (decs.filter (fun d => d.applied)).length

def countIgnored (decs : List EventDecision) : Nat :=
  (decs.filter (fun d => !d.applied)).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, decs) := runSteps input.participantCount initState input.events
  { finalState := finalSt
    decisions := decs
    appliedCount := countApplied decs
    ignoredCount := countIgnored decs }

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["participantCount", "events"] j
  let pCount ← (← OracleWire.getObjField "payload" "participantCount" j).getNat?
  OracleWire.checkSafeNat "participantCount" pCount
  let eventsJson ← OracleWire.getObjField "payload" "events" j
  let events ← OracleWire.getArrElems "events" eventsJson
  for (evJson, idx) in events.zipIdx do
    let ctx := s!"events[{idx}]"
    OracleWire.checkExactKeys ctx ["kind", "participantId"] evJson
    OracleWire.requireStrField ctx "kind" evJson
    let _ ← OracleWire.getObjField ctx "kind" evJson
    let pid ← (← OracleWire.getObjField ctx "participantId" evJson).getNat?
    OracleWire.checkSafeNat s!"{ctx}.participantId" pid
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { participantCount := 2
        events :=
          [ { kind := EventKind.startPrepare, participantId := 0 }
          , { kind := EventKind.voteYes, participantId := 0 }
          , { kind := EventKind.voteYes, participantId := 0 }
          , { kind := EventKind.voteYes, participantId := 1 }
          , { kind := EventKind.timeout, participantId := 0 } ] } =
      { finalState := { phase := Phase.committed, yesVoters := [0, 1], noVoters := [], timedOut := false }
        decisions :=
          [ { kind := EventKind.startPrepare, participantId := 0, applied := true, phaseAfter := Phase.preparing, yesCount := 0 }
          , { kind := EventKind.voteYes, participantId := 0, applied := true, phaseAfter := Phase.preparing, yesCount := 1 }
          , { kind := EventKind.voteYes, participantId := 0, applied := false, phaseAfter := Phase.preparing, yesCount := 1 }
          , { kind := EventKind.voteYes, participantId := 1, applied := true, phaseAfter := Phase.committed, yesCount := 2 }
          , { kind := EventKind.timeout, participantId := 0, applied := false, phaseAfter := Phase.committed, yesCount := 2 } ]
        appliedCount := 3
        ignoredCount := 2 } := by
  decide

example :
    evaluate
      { participantCount := 3
        events :=
          [ { kind := EventKind.startPrepare, participantId := 0 }
          , { kind := EventKind.voteYes, participantId := 0 }
          , { kind := EventKind.voteNo, participantId := 2 }
          , { kind := EventKind.voteYes, participantId := 1 } ] } =
      { finalState := { phase := Phase.aborted, yesVoters := [0], noVoters := [2], timedOut := false }
        decisions :=
          [ { kind := EventKind.startPrepare, participantId := 0, applied := true, phaseAfter := Phase.preparing, yesCount := 0 }
          , { kind := EventKind.voteYes, participantId := 0, applied := true, phaseAfter := Phase.preparing, yesCount := 1 }
          , { kind := EventKind.voteNo, participantId := 2, applied := true, phaseAfter := Phase.aborted, yesCount := 1 }
          , { kind := EventKind.voteYes, participantId := 1, applied := false, phaseAfter := Phase.aborted, yesCount := 1 } ]
        appliedCount := 3
        ignoredCount := 1 } := by
  decide

example :
    evaluate
      { participantCount := 0
        events :=
          [ { kind := EventKind.voteYes, participantId := 0 }
          , { kind := EventKind.startPrepare, participantId := 0 }
          , { kind := EventKind.voteYes, participantId := 0 }
          , { kind := EventKind.timeout, participantId := 0 }
          , { kind := EventKind.voteNo, participantId := 0 } ] } =
      { finalState := { phase := Phase.aborted, yesVoters := [], noVoters := [], timedOut := true }
        decisions :=
          [ { kind := EventKind.voteYes, participantId := 0, applied := false, phaseAfter := Phase.init, yesCount := 0 }
          , { kind := EventKind.startPrepare, participantId := 0, applied := true, phaseAfter := Phase.preparing, yesCount := 0 }
          , { kind := EventKind.voteYes, participantId := 0, applied := false, phaseAfter := Phase.preparing, yesCount := 0 }
          , { kind := EventKind.timeout, participantId := 0, applied := true, phaseAfter := Phase.aborted, yesCount := 0 }
          , { kind := EventKind.voteNo, participantId := 0, applied := false, phaseAfter := Phase.aborted, yesCount := 0 } ]
        appliedCount := 2
        ignoredCount := 3 } := by
  decide

example :
    evaluate
      { participantCount := 9007199254740991
        events :=
          [ { kind := EventKind.startPrepare, participantId := 0 }
          , { kind := EventKind.voteYes, participantId := 9007199254740990 }
          , { kind := EventKind.voteYes, participantId := 9007199254740991 } ] } =
      { finalState := { phase := Phase.preparing, yesVoters := [9007199254740990], noVoters := [], timedOut := false }
        decisions :=
          [ { kind := EventKind.startPrepare, participantId := 0, applied := true, phaseAfter := Phase.preparing, yesCount := 0 }
          , { kind := EventKind.voteYes, participantId := 9007199254740990, applied := true, phaseAfter := Phase.preparing, yesCount := 1 }
          , { kind := EventKind.voteYes, participantId := 9007199254740991, applied := false, phaseAfter := Phase.preparing, yesCount := 1 } ]
        appliedCount := 2
        ignoredCount := 1 } := by
  decide

private def StateInv (n : Nat) (st : CoordinatorState) : Prop :=
  st.yesVoters.Pairwise (· ≠ ·) ∧
    (∀ id ∈ st.yesVoters, id < n) ∧
    (st.phase = Phase.committed →
      n > 0 ∧ st.yesVoters.length = n ∧ st.noVoters = [] ∧ st.timedOut = false) ∧
    (st.phase = Phase.init → st.yesVoters = [] ∧ st.noVoters = [] ∧ st.timedOut = false) ∧
    (st.phase = Phase.preparing → st.noVoters = [] ∧ st.timedOut = false)

private theorem initState_inv (n : Nat) : StateInv n initState := by
  refine ⟨List.Pairwise.nil, ?_, ?_, ?_, ?_⟩
  · intro id hid
    simp [initState] at hid
  · intro h
    simp [initState] at h
  · intro _
    exact ⟨rfl, rfl, rfl⟩
  · intro h
    simp [initState] at h

private theorem step_preserves_inv (n : Nat) (st : CoordinatorState) (ev : Event)
    (hinv : StateInv n st) :
    StateInv n (step n st ev).1 := by
  rcases hinv with ⟨hnodup, hlt, hcomm, hinit, hprep⟩
  unfold step
  cases hphase : st.phase with
  | committed =>
      have hc := hcomm hphase
      refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
      · intro _
        exact hc
      · intro h
        simp [hphase] at h
      · intro h
        simp [hphase] at h
  | aborted =>
      refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
      · intro h
        simp [hphase] at h
      · intro h
        simp [hphase] at h
      · intro h
        simp [hphase] at h
  | init =>
      have hi := hinit hphase
      cases hev : ev.kind with
      | startPrepare =>
          refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
          · intro h; simp at h
          · intro h; simp at h
          · intro _; exact ⟨hi.2.1, hi.2.2⟩
      | voteYes =>
          refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
          · intro h; simp [hphase] at h
          · intro _; exact hi
          · intro h; simp [hphase] at h
      | voteNo =>
          refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
          · intro h; simp [hphase] at h
          · intro _; exact hi
          · intro h; simp [hphase] at h
      | timeout =>
          refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
          · intro h; simp [hphase] at h
          · intro _; exact hi
          · intro h; simp [hphase] at h
  | preparing =>
      have hp := hprep hphase
      cases hev : ev.kind with
      | startPrepare =>
          refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
          · intro h; simp [hphase] at h
          · intro h; simp [hphase] at h
          · intro _; exact hp
      | timeout =>
          refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
          · intro h; simp at h
          · intro h; simp at h
          · intro h; simp at h
      | voteNo =>
          by_cases hpid : ev.participantId < n
          · simp only [hpid, ite_true]
            refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
            · intro h; simp at h
            · intro h; simp at h
            · intro h; simp at h
          · simp only [hpid, ite_false]
            refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
            · intro h; simp [hphase] at h
            · intro h; simp [hphase] at h
            · intro _; exact hp
      | voteYes =>
          by_cases hpid : ev.participantId < n
          · by_cases hmem : ev.participantId ∈ st.yesVoters
            · simp only [hpid, hmem, ite_true]
              refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
              · intro h; simp [hphase] at h
              · intro h; simp [hphase] at h
              · intro _; exact hp
            · simp only [hpid, hmem, ite_true, ite_false]
              have hnodup' : (st.yesVoters ++ [ev.participantId]).Pairwise (· ≠ ·) := by
                rw [List.pairwise_append]
                refine ⟨hnodup, List.pairwise_singleton _ _, ?_⟩
                intro a ha b hb hab
                simp only [List.mem_singleton] at hb
                subst hb
                subst hab
                exact hmem ha
              have hlt' : ∀ id ∈ st.yesVoters ++ [ev.participantId], id < n := by
                intro id hid
                simp only [List.mem_append, List.mem_singleton] at hid
                rcases hid with hid | rfl
                · exact hlt id hid
                · exact hpid
              by_cases hfull : (st.yesVoters ++ [ev.participantId]).length = n
              · simp only [hfull, ite_true]
                refine ⟨hnodup', hlt', ?_, ?_, ?_⟩
                · intro _
                  exact ⟨Nat.zero_lt_of_lt hpid, hfull, hp.1, hp.2⟩
                · intro h; simp at h
                · intro h; simp at h
              · simp only [hfull, ite_false]
                refine ⟨hnodup', hlt', ?_, ?_, ?_⟩
                · intro h; simp at h
                · intro h; simp at h
                · intro _; exact hp
          · simp only [hpid, ite_false]
            refine ⟨hnodup, hlt, ?_, ?_, ?_⟩
            · intro h; simp [hphase] at h
            · intro h; simp [hphase] at h
            · intro _; exact hp

private theorem runSteps_preserves_inv (n : Nat) (st : CoordinatorState) (evs : List Event)
    (hinv : StateInv n st) :
    StateInv n (runSteps n st evs).1 := by
  induction evs generalizing st with
  | nil => exact hinv
  | cons ev evs ih =>
      exact ih (step n st ev).1 (step_preserves_inv n st ev hinv)

private theorem runSteps_len_and_counts (n : Nat) (st : CoordinatorState) (evs : List Event) :
    (runSteps n st evs).2.length = evs.length ∧
      countApplied (runSteps n st evs).2 + countIgnored (runSteps n st evs).2 = evs.length := by
  induction evs generalizing st with
  | nil => simp [runSteps, countApplied, countIgnored]
  | cons ev evs ih =>
      have ih1 := ih (step n st ev).1
      cases ha : (step n st ev).2.applied <;>
        simp [runSteps, countApplied, countIgnored, ha] at ih1 ⊢ <;>
        omega

theorem initState_eq :
    initState =
      { phase := Phase.init
        yesVoters := []
        noVoters := []
        timedOut := false } :=
  rfl

theorem step_committed_absorbing (n : Nat) (st : CoordinatorState) (ev : Event)
    (hcomm : st.phase = Phase.committed) :
    (step n st ev).1 = st ∧
      (step n st ev).2.applied = false ∧
      (step n st ev).2.phaseAfter = Phase.committed := by
  simp [step, hcomm]

theorem step_aborted_absorbing (n : Nat) (st : CoordinatorState) (ev : Event)
    (habort : st.phase = Phase.aborted) :
    (step n st ev).1 = st ∧
      (step n st ev).2.applied = false ∧
      (step n st ev).2.phaseAfter = Phase.aborted := by
  simp [step, habort]

theorem runSteps_committed_absorbing (n : Nat) (st : CoordinatorState) (evs : List Event)
    (hcomm : st.phase = Phase.committed) :
    (runSteps n st evs).1 = st := by
  induction evs with
  | nil => rfl
  | cons ev evs ih =>
      have h := step_committed_absorbing n st ev hcomm
      simpa [runSteps, h.1] using ih

theorem runSteps_aborted_absorbing (n : Nat) (st : CoordinatorState) (evs : List Event)
    (habort : st.phase = Phase.aborted) :
    (runSteps n st evs).1 = st := by
  induction evs with
  | nil => rfl
  | cons ev evs ih =>
      have h := step_aborted_absorbing n st ev habort
      simpa [runSteps, h.1] using ih

theorem step_init_only_to_preparing (n : Nat) (st : CoordinatorState) (ev : Event)
    (hinit : st.phase = Phase.init) :
    (step n st ev).1.phase = Phase.init ∨ (step n st ev).1.phase = Phase.preparing := by
  unfold step
  simp only [hinit]
  cases hkind : ev.kind <;> simp [hinit]

theorem step_timeout_in_preparing_aborts (n : Nat) (st : CoordinatorState) (ev : Event)
    (hprep : st.phase = Phase.preparing) (hto : ev.kind = EventKind.timeout) :
    (step n st ev).1.phase = Phase.aborted ∧
      (step n st ev).1.timedOut = true ∧
      (step n st ev).2.applied = true := by
  simp [step, hprep, hto]

theorem evaluate_commit_requires_all_yes (input : SpecInput)
    (hcomm : (evaluate input).finalState.phase = Phase.committed) :
    input.participantCount > 0 ∧
      (evaluate input).finalState.yesVoters.length = input.participantCount ∧
      (evaluate input).finalState.yesVoters.Pairwise (· ≠ ·) ∧
      (∀ id ∈ (evaluate input).finalState.yesVoters, id < input.participantCount) ∧
      (evaluate input).finalState.noVoters = [] ∧
      (evaluate input).finalState.timedOut = false := by
  unfold evaluate at hcomm ⊢
  have hinv := runSteps_preserves_inv input.participantCount initState input.events (initState_inv _)
  rcases hinv with ⟨hnodup, hlt, hreq, _, _⟩
  have hc := hreq hcomm
  exact ⟨hc.1, hc.2.1, hnodup, hlt, hc.2.2.1, hc.2.2.2⟩

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).decisions.length = input.events.length ∧
      (evaluate input).appliedCount + (evaluate input).ignoredCount = input.events.length := by
  unfold evaluate
  exact runSteps_len_and_counts input.participantCount initState input.events

end Specs.TwoPhaseCommit
