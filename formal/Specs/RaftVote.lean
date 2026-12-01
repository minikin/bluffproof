import Lean.Data.Json
import Specs.OracleWire

namespace Specs.RaftVote

open Lean (FromJson ToJson)

structure VoterState where
  currentTerm : Nat
  votedFor : Option Nat
  lastLogTerm : Nat
  lastLogIndex : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure RequestVote where
  term : Nat
  candidateId : Nat
  lastLogTerm : Nat
  lastLogIndex : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive DenialReason where
  | none
  | staleTerm
  | alreadyVoted
  | staleLog
  deriving Repr, DecidableEq, FromJson, ToJson

structure VoteDecision where
  requestTerm : Nat
  candidateId : Nat
  responseTerm : Nat
  voteGranted : Bool
  reason : DenialReason
  votedForAfter : Option Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  initialState : VoterState
  requests : List RequestVote
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : VoterState
  decisions : List VoteDecision
  grantedCount : Nat
  deniedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def isLogUpToDate (st : VoterState) (req : RequestVote) : Bool :=
  decide (st.lastLogTerm < req.lastLogTerm) ||
    (decide (st.lastLogTerm = req.lastLogTerm) && decide (st.lastLogIndex ≤ req.lastLogIndex))

def canVoteFor (st : VoterState) (cid : Nat) : Bool :=
  match st.votedFor with
  | none => true
  | some c => decide (c = cid)

def stepInTerm (st : VoterState) (req : RequestVote) : VoterState × VoteDecision :=
  if !canVoteFor st req.candidateId then
    ( st
    , { requestTerm := req.term
        candidateId := req.candidateId
        responseTerm := st.currentTerm
        voteGranted := false
        reason := DenialReason.alreadyVoted
        votedForAfter := st.votedFor } )
  else if !isLogUpToDate st req then
    ( st
    , { requestTerm := req.term
        candidateId := req.candidateId
        responseTerm := st.currentTerm
        voteGranted := false
        reason := DenialReason.staleLog
        votedForAfter := st.votedFor } )
  else
    ( { st with votedFor := some req.candidateId }
    , { requestTerm := req.term
        candidateId := req.candidateId
        responseTerm := st.currentTerm
        voteGranted := true
        reason := DenialReason.none
        votedForAfter := some req.candidateId } )

def step (st : VoterState) (req : RequestVote) : VoterState × VoteDecision :=
  if req.term < st.currentTerm then
    ( st
    , { requestTerm := req.term
        candidateId := req.candidateId
        responseTerm := st.currentTerm
        voteGranted := false
        reason := DenialReason.staleTerm
        votedForAfter := st.votedFor } )
  else if st.currentTerm < req.term then
    stepInTerm { st with currentTerm := req.term, votedFor := none } req
  else
    stepInTerm st req

def runSteps (st : VoterState) : List RequestVote → VoterState × List VoteDecision
  | [] => (st, [])
  | r :: rs =>
      let (st', d) := step st r
      let (finalSt, ds) := runSteps st' rs
      (finalSt, d :: ds)

def countGranted (decs : List VoteDecision) : Nat :=
  (decs.filter (fun d => d.voteGranted)).length

def countDenied (decs : List VoteDecision) : Nat :=
  (decs.filter (fun d => !d.voteGranted)).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, decs) := runSteps input.initialState input.requests
  { finalState := finalSt
    decisions := decs
    grantedCount := countGranted decs
    deniedCount := countDenied decs }

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["initialState", "requests"] j
  let initJson ← OracleWire.getObjField "payload" "initialState" j
  OracleWire.checkExactKeys "initialState"
    ["currentTerm", "votedFor", "lastLogTerm", "lastLogIndex"] initJson
  let curTerm ← (← OracleWire.getObjField "initialState" "currentTerm" initJson).getNat?
  OracleWire.checkSafeNat "initialState.currentTerm" curTerm
  let vfJson ← OracleWire.getObjField "initialState" "votedFor" initJson
  match vfJson with
  | .null => pure ()
  | _ => do
      let vf ← vfJson.getNat?
      OracleWire.checkSafeNat "initialState.votedFor" vf
  let llt ← (← OracleWire.getObjField "initialState" "lastLogTerm" initJson).getNat?
  OracleWire.checkSafeNat "initialState.lastLogTerm" llt
  let lli ← (← OracleWire.getObjField "initialState" "lastLogIndex" initJson).getNat?
  OracleWire.checkSafeNat "initialState.lastLogIndex" lli
  let reqsJson ← OracleWire.getObjField "payload" "requests" j
  let reqs ← OracleWire.getArrElems "requests" reqsJson
  for (reqJson, idx) in reqs.zipIdx do
    let ctx := s!"requests[{idx}]"
    OracleWire.checkExactKeys ctx ["term", "candidateId", "lastLogTerm", "lastLogIndex"] reqJson
    let term ← (← OracleWire.getObjField ctx "term" reqJson).getNat?
    OracleWire.checkSafeNat s!"{ctx}.term" term
    let cid ← (← OracleWire.getObjField ctx "candidateId" reqJson).getNat?
    OracleWire.checkSafeNat s!"{ctx}.candidateId" cid
    let reqLlt ← (← OracleWire.getObjField ctx "lastLogTerm" reqJson).getNat?
    OracleWire.checkSafeNat s!"{ctx}.lastLogTerm" reqLlt
    let reqLli ← (← OracleWire.getObjField ctx "lastLogIndex" reqJson).getNat?
    OracleWire.checkSafeNat s!"{ctx}.lastLogIndex" reqLli
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { initialState := { currentTerm := 2, votedFor := none, lastLogTerm := 2, lastLogIndex := 5 }
        requests :=
          [ { term := 1, candidateId := 10, lastLogTerm := 3, lastLogIndex := 1 }
          , { term := 2, candidateId := 11, lastLogTerm := 2, lastLogIndex := 5 }
          , { term := 2, candidateId := 12, lastLogTerm := 3, lastLogIndex := 9 }
          , { term := 2, candidateId := 11, lastLogTerm := 2, lastLogIndex := 5 }
          , { term := 3, candidateId := 12, lastLogTerm := 2, lastLogIndex := 4 }
          , { term := 3, candidateId := 13, lastLogTerm := 3, lastLogIndex := 1 }
          , { term := 3, candidateId := 11, lastLogTerm := 3, lastLogIndex := 2 } ] } =
      { finalState := { currentTerm := 3, votedFor := some 13, lastLogTerm := 2, lastLogIndex := 5 }
        decisions :=
          [ { requestTerm := 1, candidateId := 10, responseTerm := 2, voteGranted := false, reason := DenialReason.staleTerm, votedForAfter := none }
          , { requestTerm := 2, candidateId := 11, responseTerm := 2, voteGranted := true, reason := DenialReason.none, votedForAfter := some 11 }
          , { requestTerm := 2, candidateId := 12, responseTerm := 2, voteGranted := false, reason := DenialReason.alreadyVoted, votedForAfter := some 11 }
          , { requestTerm := 2, candidateId := 11, responseTerm := 2, voteGranted := true, reason := DenialReason.none, votedForAfter := some 11 }
          , { requestTerm := 3, candidateId := 12, responseTerm := 3, voteGranted := false, reason := DenialReason.staleLog, votedForAfter := none }
          , { requestTerm := 3, candidateId := 13, responseTerm := 3, voteGranted := true, reason := DenialReason.none, votedForAfter := some 13 }
          , { requestTerm := 3, candidateId := 11, responseTerm := 3, voteGranted := false, reason := DenialReason.alreadyVoted, votedForAfter := some 13 } ]
        grantedCount := 3
        deniedCount := 4 } := by
  decide

example :
    evaluate
      { initialState := { currentTerm := 4, votedFor := some 9, lastLogTerm := 3, lastLogIndex := 100 }
        requests :=
          [ { term := 5, candidateId := 1, lastLogTerm := 4, lastLogIndex := 0 } ] } =
      { finalState := { currentTerm := 5, votedFor := some 1, lastLogTerm := 3, lastLogIndex := 100 }
        decisions :=
          [ { requestTerm := 5, candidateId := 1, responseTerm := 5, voteGranted := true, reason := DenialReason.none, votedForAfter := some 1 } ]
        grantedCount := 1
        deniedCount := 0 } := by
  decide

example :
    evaluate
      { initialState := { currentTerm := 9007199254740991, votedFor := some 7, lastLogTerm := 10, lastLogIndex := 50 }
        requests :=
          [ { term := 9007199254740991, candidateId := 8, lastLogTerm := 99, lastLogIndex := 99 }
          , { term := 9007199254740991, candidateId := 7, lastLogTerm := 10, lastLogIndex := 49 } ] } =
      { finalState := { currentTerm := 9007199254740991, votedFor := some 7, lastLogTerm := 10, lastLogIndex := 50 }
        decisions :=
          [ { requestTerm := 9007199254740991, candidateId := 8, responseTerm := 9007199254740991, voteGranted := false, reason := DenialReason.alreadyVoted, votedForAfter := some 7 }
          , { requestTerm := 9007199254740991, candidateId := 7, responseTerm := 9007199254740991, voteGranted := false, reason := DenialReason.staleLog, votedForAfter := some 7 } ]
        grantedCount := 0
        deniedCount := 2 } := by
  decide

example :
    evaluate
      { initialState := { currentTerm := 0, votedFor := none, lastLogTerm := 0, lastLogIndex := 0 }
        requests := [] } =
      { finalState := { currentTerm := 0, votedFor := none, lastLogTerm := 0, lastLogIndex := 0 }
        decisions := []
        grantedCount := 0
        deniedCount := 0 } := by
  decide

private theorem stepInTerm_props (st : VoterState) (req : RequestVote) :
    (stepInTerm st req).1.currentTerm = st.currentTerm ∧
      (stepInTerm st req).1.lastLogTerm = st.lastLogTerm ∧
      (stepInTerm st req).1.lastLogIndex = st.lastLogIndex ∧
      (stepInTerm st req).2.candidateId = req.candidateId ∧
      (stepInTerm st req).2.responseTerm = st.currentTerm ∧
      (stepInTerm st req).2.votedForAfter = (stepInTerm st req).1.votedFor := by
  unfold stepInTerm
  split
  · simp
  · split <;> simp

private theorem step_candidateId (st : VoterState) (req : RequestVote) :
    (step st req).2.candidateId = req.candidateId := by
  unfold step
  split
  · rfl
  · split <;> exact (stepInTerm_props _ req).2.2.2.1

private theorem step_granted_state (st : VoterState) (req : RequestVote)
    (hgrant : (step st req).2.voteGranted = true) :
    st.currentTerm ≤ req.term ∧
      (step st req).1.currentTerm = req.term ∧
      (step st req).1.votedFor = some req.candidateId ∧
      (step st req).2.responseTerm = req.term ∧
      isLogUpToDate st req = true := by
  unfold step at hgrant ⊢
  by_cases hlt : req.term < st.currentTerm
  · simp [hlt] at hgrant
  · have hle : st.currentTerm ≤ req.term := Nat.le_of_not_lt hlt
    simp only [hlt, ite_false] at hgrant ⊢
    by_cases hgt : st.currentTerm < req.term
    · simp only [hgt, ite_true, stepInTerm] at hgrant ⊢
      by_cases hcan : canVoteFor { st with currentTerm := req.term, votedFor := none } req.candidateId
      · by_cases hlog : isLogUpToDate { st with currentTerm := req.term, votedFor := none } req
        · have hlog' : isLogUpToDate st req = true := by simpa [isLogUpToDate] using hlog
          simp [hcan, hlog, hle, hlog']
        · simp [hcan, hlog] at hgrant
      · simp [hcan] at hgrant
    · have heq : req.term = st.currentTerm := Nat.le_antisymm (Nat.le_of_not_lt hgt) hle
      simp only [hgt, ite_false, stepInTerm] at hgrant ⊢
      by_cases hcan : canVoteFor st req.candidateId
      · by_cases hlog : isLogUpToDate st req
        · simp [hcan, hlog, heq]
        · simp [hcan, hlog] at hgrant
      · simp [hcan] at hgrant

private theorem step_preserves_voted_in_term (st : VoterState) (req : RequestVote) (c : Nat)
    (hvoted : st.votedFor = some c)
    (hsame : (step st req).1.currentTerm = st.currentTerm) :
    (step st req).1.votedFor = some c := by
  unfold step at hsame ⊢
  by_cases hlt : req.term < st.currentTerm
  · simp [hlt, hvoted]
  · simp only [hlt, ite_false] at hsame ⊢
    by_cases hgt : st.currentTerm < req.term
    · simp only [hgt, ite_true] at hsame
      rw [(stepInTerm_props _ req).1] at hsame
      dsimp only at hsame
      omega
    · simp only [hgt, ite_false, stepInTerm]
      by_cases hcand : c = req.candidateId
      · have hcan : canVoteFor st req.candidateId = true := by simp [canVoteFor, hvoted, hcand]
        simp only [hcan, Bool.not_true, Bool.false_eq_true, ite_false]
        split <;> simp [hvoted, hcand]
      · have hcan : canVoteFor st req.candidateId = false := by simp [canVoteFor, hvoted, hcand]
        simp [hcan, hvoted]

private theorem step_term_le (st : VoterState) (req : RequestVote) :
    st.currentTerm ≤ (step st req).1.currentTerm := by
  unfold step
  by_cases hlt : req.term < st.currentTerm
  · simp [hlt]
  · simp only [hlt, ite_false]
    by_cases hgt : st.currentTerm < req.term
    · simp only [hgt, ite_true, (stepInTerm_props _ req).1]
      omega
    · simp only [hgt, ite_false, (stepInTerm_props _ req).1]
      exact Nat.le_refl _

private theorem runSteps_term_monotone (st : VoterState) (reqs : List RequestVote) :
    st.currentTerm ≤ (runSteps st reqs).1.currentTerm := by
  induction reqs generalizing st with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
      exact Nat.le_trans (step_term_le st r) (ih (step st r).1)

private theorem runSteps_granted_ge_term (st : VoterState) (reqs : List RequestVote) (x : VoteDecision)
    (hx : x ∈ (runSteps st reqs).2) (hxg : x.voteGranted = true) :
    st.currentTerm ≤ x.responseTerm := by
  induction reqs generalizing st with
  | nil => simp [runSteps] at hx
  | cons r rs ih =>
      simp only [runSteps, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hgs := step_granted_state st r hxg
        rw [hgs.2.2.2.1]
        exact hgs.1
      · exact Nat.le_trans (step_term_le st r) (ih (step st r).1 hx)

private theorem runSteps_keeps_votedFor_if_term_eq (st : VoterState) (reqs : List RequestVote) (c : Nat)
    (hvoted : st.votedFor = some c) :
    ∀ d ∈ (runSteps st reqs).2, d.voteGranted = true → d.responseTerm = st.currentTerm →
      d.candidateId = c := by
  induction reqs generalizing st with
  | nil =>
      intro d hd
      simp [runSteps] at hd
  | cons r rs ih =>
      intro d hd hgrant hterm
      simp only [runSteps, List.mem_cons] at hd
      rcases hd with rfl | hd
      · have hgs := step_granted_state st r hgrant
        have hrterm : r.term = st.currentTerm := by rw [← hgs.2.2.2.1, hterm]
        have hsame : (step st r).1.currentTerm = st.currentTerm := by rw [hgs.2.1, hrterm]
        have hv1 := step_preserves_voted_in_term st r c hvoted hsame
        rw [hgs.2.2.1] at hv1
        injection hv1 with hc
        rw [step_candidateId]
        exact hc
      · by_cases hsame : (step st r).1.currentTerm = st.currentTerm
        · have hv1 := step_preserves_voted_in_term st r c hvoted hsame
          exact ih (step st r).1 hv1 d hd hgrant (by rw [hsame]; exact hterm)
        · have h1 := step_term_le st r
          have hgt : st.currentTerm < (step st r).1.currentTerm := Nat.lt_of_le_of_ne h1 (Ne.symm hsame)
          have hle := runSteps_granted_ge_term (step st r).1 rs d hd hgrant
          omega

private theorem runSteps_safety (st : VoterState) (reqs : List RequestVote)
    (d1 d2 : VoteDecision) (h1 : d1 ∈ (runSteps st reqs).2) (h2 : d2 ∈ (runSteps st reqs).2)
    (hg1 : d1.voteGranted = true) (hg2 : d2.voteGranted = true)
    (ht : d1.responseTerm = d2.responseTerm) :
    d1.candidateId = d2.candidateId := by
  induction reqs generalizing st with
  | nil => simp [runSteps] at h1
  | cons r rs ih =>
      simp only [runSteps, List.mem_cons] at h1 h2
      rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
      · rfl
      · have hgs := step_granted_state st r hg1
        have heq : d2.responseTerm = (step st r).1.currentTerm := by
          rw [← ht, hgs.2.2.2.1, hgs.2.1]
        have hcid := runSteps_keeps_votedFor_if_term_eq (step st r).1 rs r.candidateId hgs.2.2.1 d2 h2 hg2 heq
        rw [step_candidateId]
        exact hcid.symm
      · have hgs := step_granted_state st r hg2
        have heq : d1.responseTerm = (step st r).1.currentTerm := by
          rw [ht, hgs.2.2.2.1, hgs.2.1]
        have hcid := runSteps_keeps_votedFor_if_term_eq (step st r).1 rs r.candidateId hgs.2.2.1 d1 h1 hg1 heq
        rw [step_candidateId]
        exact hcid
      · exact ih (step st r).1 h1 h2

private theorem runSteps_len_and_counts (st : VoterState) (reqs : List RequestVote) :
    (runSteps st reqs).2.length = reqs.length ∧
      countGranted (runSteps st reqs).2 + countDenied (runSteps st reqs).2 = reqs.length := by
  induction reqs generalizing st with
  | nil => simp [runSteps, countGranted, countDenied]
  | cons r rs ih =>
      have ih1 := ih (step st r).1
      cases hg : (step st r).2.voteGranted <;>
        simp [runSteps, countGranted, countDenied, hg] at ih1 ⊢ <;>
        omega

theorem step_term_monotonic (st : VoterState) (req : RequestVote) :
    st.currentTerm ≤ (step st req).1.currentTerm ∧
      (step st req).2.responseTerm = (step st req).1.currentTerm ∧
      (step st req).2.votedForAfter = (step st req).1.votedFor := by
  refine ⟨step_term_le st req, ?_⟩
  unfold step
  by_cases hlt : req.term < st.currentTerm
  · simp [hlt]
  · simp only [hlt, ite_false]
    by_cases hgt : st.currentTerm < req.term
    · simp only [hgt, ite_true]
      have hp := stepInTerm_props { st with currentTerm := req.term, votedFor := none } req
      exact ⟨hp.2.2.2.2.1.trans hp.1.symm, hp.2.2.2.2.2⟩
    · simp only [hgt, ite_false]
      have hp := stepInTerm_props st req
      exact ⟨hp.2.2.2.2.1.trans hp.1.symm, hp.2.2.2.2.2⟩

theorem step_log_unchanged (st : VoterState) (req : RequestVote) :
    (step st req).1.lastLogTerm = st.lastLogTerm ∧
      (step st req).1.lastLogIndex = st.lastLogIndex := by
  unfold step
  by_cases hlt : req.term < st.currentTerm
  · simp [hlt]
  · simp only [hlt, ite_false]
    by_cases hgt : st.currentTerm < req.term
    · simp only [hgt, ite_true]
      have hp := stepInTerm_props { st with currentTerm := req.term, votedFor := none } req
      exact ⟨hp.2.1, hp.2.2.1⟩
    · simp only [hgt, ite_false]
      have hp := stepInTerm_props st req
      exact ⟨hp.2.1, hp.2.2.1⟩

theorem step_stale_term_rejected (st : VoterState) (req : RequestVote)
    (hlt : req.term < st.currentTerm) :
    (step st req).1 = st ∧
      (step st req).2.voteGranted = false ∧
      (step st req).2.reason = DenialReason.staleTerm := by
  simp [step, hlt]

theorem step_higher_term_steps_down (st : VoterState) (req : RequestVote)
    (hgt : st.currentTerm < req.term) :
    (step st req).1.currentTerm = req.term ∧
      (¬ isLogUpToDate st req →
        (step st req).1.votedFor = none ∧
        (step st req).2.voteGranted = false ∧
        (step st req).2.reason = DenialReason.staleLog) := by
  have hnotlt : ¬ req.term < st.currentTerm := Nat.not_lt_of_gt hgt
  refine ⟨?_, ?_⟩
  · unfold step
    simp only [hnotlt, ite_false, hgt, ite_true]
    exact (stepInTerm_props { st with currentTerm := req.term, votedFor := none } req).1
  · intro hstale
    unfold step
    simp only [hnotlt, ite_false, hgt, ite_true, stepInTerm, canVoteFor]
    have hlog : isLogUpToDate { st with currentTerm := req.term, votedFor := none } req = false := by
      simpa [isLogUpToDate] using hstale
    simp [hlog]

theorem step_at_most_one_vote_same_term (st : VoterState) (req : RequestVote) (c : Nat)
    (hterm : req.term = st.currentTerm) (hvoted : st.votedFor = some c)
    (hne : req.candidateId ≠ c) :
    (step st req).2.voteGranted = false ∧
      (step st req).2.reason = DenialReason.alreadyVoted ∧
      (step st req).1 = st := by
  have hne' : c ≠ req.candidateId := hne.symm
  simp [step, stepInTerm, canVoteFor, hterm, hvoted, hne']

theorem step_granted_implies_up_to_date_and_voted (st : VoterState) (req : RequestVote)
    (hgrant : (step st req).2.voteGranted = true) :
    st.currentTerm ≤ req.term ∧
      (step st req).1.currentTerm = req.term ∧
      (step st req).1.votedFor = some req.candidateId ∧
      isLogUpToDate st req = true := by
  have h := step_granted_state st req hgrant
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

theorem evaluate_at_most_one_candidate_per_term (input : SpecInput)
    (d1 d2 : VoteDecision)
    (h1 : d1 ∈ (evaluate input).decisions) (h2 : d2 ∈ (evaluate input).decisions)
    (hg1 : d1.voteGranted = true) (hg2 : d2.voteGranted = true)
    (ht : d1.responseTerm = d2.responseTerm) :
    d1.candidateId = d2.candidateId := by
  unfold evaluate at h1 h2
  exact runSteps_safety input.initialState input.requests d1 d2 h1 h2 hg1 hg2 ht

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).decisions.length = input.requests.length ∧
      (evaluate input).grantedCount + (evaluate input).deniedCount = input.requests.length := by
  unfold evaluate
  exact runSteps_len_and_counts input.initialState input.requests

theorem evaluate_term_monotonic (input : SpecInput) :
    input.initialState.currentTerm ≤ (evaluate input).finalState.currentTerm := by
  unfold evaluate
  exact runSteps_term_monotone input.initialState input.requests

end Specs.RaftVote
