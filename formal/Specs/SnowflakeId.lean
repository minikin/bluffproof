import Lean.Data.Json
import Specs.OracleWire

namespace Specs.SnowflakeId

open Lean (FromJson ToJson)

def maxRelTs : Nat := 34359738367
def maxWorkerId : Nat := 255
def maxSeqCap : Nat := 1023
def workerShift : Nat := 1024
def tsShift : Nat := 262144

structure Config where
  epochMs : Nat
  workerId : Nat
  initialTimeMs : Nat
  maxSeq : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure AllocRequest where
  requestId : Nat
  timestampMs : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive AllocOutcome where
  | allocated
  | overflow
  deriving Repr, DecidableEq, FromJson, ToJson

structure AllocDecision where
  requestId : Nat
  outcome : AllocOutcome
  id : Nat
  timestampMs : Nat
  seq : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure AllocatorState where
  workerId : Nat
  maxSeq : Nat
  nextMs : Nat
  nextSeq : Nat
  exhausted : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  config : Config
  requests : List AllocRequest
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : AllocatorState
  decisions : List AllocDecision
  allocatedCount : Nat
  overflowCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def initState (cfg : Config) : AllocatorState :=
  { workerId := Nat.min cfg.workerId maxWorkerId
    maxSeq := Nat.min cfg.maxSeq maxSeqCap
    nextMs := Nat.max cfg.initialTimeMs cfg.epochMs
    nextSeq := 0
    exhausted := false }

def packId (relTs workerId seq : Nat) : Nat :=
  relTs * tsShift + workerId * workerShift + seq

private def stepCandMs (cfg : Config) (st : AllocatorState) (req : AllocRequest) : Nat :=
  Nat.max (Nat.max st.nextMs cfg.epochMs) req.timestampMs

private def stepCandSeq (st : AllocatorState) (candMs : Nat) : Nat :=
  if candMs == st.nextMs then st.nextSeq else 0

private def nextAllocState (st : AllocatorState) (candMs candSeq relTs : Nat) : AllocatorState :=
  if candSeq < st.maxSeq then
    { st with nextMs := candMs, nextSeq := candSeq + 1, exhausted := false }
  else if candMs < OracleWire.maxSafeInt && relTs < maxRelTs then
    { st with nextMs := candMs + 1, nextSeq := 0, exhausted := false }
  else
    { st with nextMs := candMs, nextSeq := candSeq, exhausted := true }

def step (cfg : Config) (st : AllocatorState) (req : AllocRequest) : AllocatorState × AllocDecision :=
  if st.exhausted then
    ( st
    , { requestId := req.requestId
        outcome := AllocOutcome.overflow
        id := 0
        timestampMs := st.nextMs
        seq := st.nextSeq } )
  else
    let candMs := stepCandMs cfg st req
    let candSeq := stepCandSeq st candMs
    let relTs := candMs - cfg.epochMs
    if relTs ≤ maxRelTs && candSeq ≤ st.maxSeq then
      ( nextAllocState st candMs candSeq relTs
      , { requestId := req.requestId
          outcome := AllocOutcome.allocated
          id := packId relTs st.workerId candSeq
          timestampMs := candMs
          seq := candSeq } )
    else
      ( st
      , { requestId := req.requestId
          outcome := AllocOutcome.overflow
          id := 0
          timestampMs := candMs
          seq := candSeq } )

def runSteps (cfg : Config) (st : AllocatorState) :
    List AllocRequest → AllocatorState × List AllocDecision
  | [] => (st, [])
  | req :: rest =>
      let (st', dec) := step cfg st req
      let (finalSt, decs) := runSteps cfg st' rest
      (finalSt, dec :: decs)

def countOutcome (target : AllocOutcome) (decs : List AllocDecision) : Nat :=
  (decs.filter (fun d => decide (d.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, decs) := runSteps input.config (initState input.config) input.requests
  { finalState := finalSt
    decisions := decs
    allocatedCount := countOutcome AllocOutcome.allocated decs
    overflowCount := countOutcome AllocOutcome.overflow decs }

private def checkSafeNatField (ctx : String) (field : String) (j : Lean.Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← Lean.fromJson? (α := Nat) val
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["config", "requests"] j
  let cfgJson ← OracleWire.getObjField "payload" "config" j
  OracleWire.checkExactKeys "config" ["epochMs", "workerId", "initialTimeMs", "maxSeq"] cfgJson
  checkSafeNatField "config" "epochMs" cfgJson
  checkSafeNatField "config" "workerId" cfgJson
  checkSafeNatField "config" "initialTimeMs" cfgJson
  checkSafeNatField "config" "maxSeq" cfgJson
  let reqsJson ← OracleWire.getObjField "payload" "requests" j
  let reqElems ← OracleWire.getArrElems "requests" reqsJson
  for (item, idx) in reqElems.zipIdx do
    let ctx := s!"requests[{idx}]"
    OracleWire.checkExactKeys ctx ["requestId", "timestampMs"] item
    checkSafeNatField ctx "requestId" item
    checkSafeNatField ctx "timestampMs" item
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { config := { epochMs := 1000, workerId := 5, initialTimeMs := 1010, maxSeq := 2 }
        requests :=
          [ { requestId := 1, timestampMs := 1010 }
          , { requestId := 2, timestampMs := 1010 }
          , { requestId := 3, timestampMs := 1010 }
          , { requestId := 4, timestampMs := 1005 }
          , { requestId := 5, timestampMs := 1015 } ] } =
      { finalState :=
          { workerId := 5, maxSeq := 2, nextMs := 1015, nextSeq := 1, exhausted := false }
        decisions :=
          [ { requestId := 1, outcome := AllocOutcome.allocated, id := 2626560, timestampMs := 1010, seq := 0 }
          , { requestId := 2, outcome := AllocOutcome.allocated, id := 2626561, timestampMs := 1010, seq := 1 }
          , { requestId := 3, outcome := AllocOutcome.allocated, id := 2626562, timestampMs := 1010, seq := 2 }
          , { requestId := 4, outcome := AllocOutcome.allocated, id := 2888704, timestampMs := 1011, seq := 0 }
          , { requestId := 5, outcome := AllocOutcome.allocated, id := 3937280, timestampMs := 1015, seq := 0 } ]
        allocatedCount := 5
        overflowCount := 0 } := by
  decide

example :
    evaluate
      { config := { epochMs := 500, workerId := 300, initialTimeMs := 400, maxSeq := 0 }
        requests :=
          [ { requestId := 10, timestampMs := 450 }
          , { requestId := 11, timestampMs := 450 } ] } =
      { finalState :=
          { workerId := 255, maxSeq := 0, nextMs := 502, nextSeq := 0, exhausted := false }
        decisions :=
          [ { requestId := 10, outcome := AllocOutcome.allocated, id := 261120, timestampMs := 500, seq := 0 }
          , { requestId := 11, outcome := AllocOutcome.allocated, id := 523264, timestampMs := 501, seq := 0 } ]
        allocatedCount := 2
        overflowCount := 0 } := by
  decide

example :
    evaluate
      { config := { epochMs := 0, workerId := 1, initialTimeMs := 34359738367, maxSeq := 1 }
        requests :=
          [ { requestId := 1, timestampMs := 34359738367 }
          , { requestId := 2, timestampMs := 34359738367 }
          , { requestId := 3, timestampMs := 34359738367 } ] } =
      { finalState :=
          { workerId := 1, maxSeq := 1, nextMs := 34359738367, nextSeq := 1, exhausted := true }
        decisions :=
          [ { requestId := 1, outcome := AllocOutcome.allocated, id := 9007199254479872, timestampMs := 34359738367, seq := 0 }
          , { requestId := 2, outcome := AllocOutcome.allocated, id := 9007199254479873, timestampMs := 34359738367, seq := 1 }
          , { requestId := 3, outcome := AllocOutcome.overflow, id := 0, timestampMs := 34359738367, seq := 1 } ]
        allocatedCount := 2
        overflowCount := 1 } := by
  simp [evaluate, runSteps, step, stepCandMs, stepCandSeq, nextAllocState, packId, countOutcome, initState,
    maxRelTs, maxWorkerId, maxSeqCap, workerShift, tsShift, OracleWire.maxSafeInt]

private def StateInv (cfg : Config) (st : AllocatorState) : Prop :=
  st.workerId ≤ maxWorkerId ∧
    st.maxSeq ≤ maxSeqCap ∧
    cfg.epochMs ≤ st.nextMs ∧
    st.nextSeq ≤ st.maxSeq

private theorem nextAllocState_fields (st : AllocatorState) (candMs candSeq relTs : Nat) :
    (nextAllocState st candMs candSeq relTs).workerId = st.workerId ∧
      (nextAllocState st candMs candSeq relTs).maxSeq = st.maxSeq := by
  unfold nextAllocState
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

private theorem nextAllocState_inv (cfg : Config) (st : AllocatorState) (candMs candSeq relTs : Nat)
    (hinv : StateInv cfg st) (hep : cfg.epochMs ≤ candMs) (hcs : candSeq ≤ st.maxSeq) :
    StateInv cfg (nextAllocState st candMs candSeq relTs) := by
  rcases hinv with ⟨hw, hms, _, _⟩
  unfold nextAllocState
  split
  · refine ⟨hw, hms, hep, ?_⟩
    dsimp only
    omega
  · split
    · refine ⟨hw, hms, ?_, ?_⟩ <;> dsimp only <;> omega
    · exact ⟨hw, hms, hep, hcs⟩

private theorem step_stateInv (cfg : Config) (st : AllocatorState) (req : AllocRequest)
    (hinv : StateInv cfg st) :
    StateInv cfg (step cfg st req).1 := by
  unfold step
  by_cases hexh : st.exhausted
  · simp [hexh, hinv]
  · simp only [hexh, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      apply nextAllocState_inv cfg st _ _ _ hinv
      · have : cfg.epochMs ≤ Nat.max st.nextMs cfg.epochMs := Nat.le_max_right _ _
        exact Nat.le_trans this (Nat.le_max_left _ _)
      · exact hcond.2
    · exact hinv

private theorem step_cursor_advance (cfg : Config) (st : AllocatorState) (req : AllocRequest)
    (hinv : StateInv cfg st)
    (halloc : (step cfg st req).2.outcome = AllocOutcome.allocated) :
    let d := (step cfg st req).2
    let st' := (step cfg st req).1
    cfg.epochMs ≤ d.timestampMs ∧
      d.timestampMs - cfg.epochMs ≤ maxRelTs ∧
      d.seq ≤ st.maxSeq ∧
      st'.workerId = st.workerId ∧
      st'.maxSeq = st.maxSeq ∧
      (st.nextMs < d.timestampMs ∨ (d.timestampMs = st.nextMs ∧ st.nextSeq ≤ d.seq)) ∧
      (st'.exhausted = false →
        (d.timestampMs < st'.nextMs ∨ (d.timestampMs = st'.nextMs ∧ d.seq < st'.nextSeq))) := by
  rcases hinv with ⟨_, _, hep, _⟩
  unfold step at halloc ⊢
  by_cases hexh : st.exhausted
  · simp [hexh] at halloc
  · simp only [hexh, Bool.false_eq_true, ↓reduceIte] at halloc ⊢
    split at halloc
    · rename_i hcond
      have hcond' := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
      simp only [hcond, ↓reduceIte]
      have hmin : Nat.max st.nextMs cfg.epochMs = st.nextMs := Nat.max_eq_left hep
      have hcand_ge : st.nextMs ≤ stepCandMs cfg st req := by
        unfold stepCandMs
        rw [hmin]
        exact Nat.le_max_left _ _
      have hfields := nextAllocState_fields st
        (stepCandMs cfg st req) (stepCandSeq st (stepCandMs cfg st req))
        (stepCandMs cfg st req - cfg.epochMs)
      refine ⟨Nat.le_trans hep hcand_ge, hcond'.1, hcond'.2, hfields.1, hfields.2, ?_, ?_⟩
      · by_cases hlt : st.nextMs < stepCandMs cfg st req
        · exact Or.inl hlt
        · have heq : stepCandMs cfg st req = st.nextMs := by omega
          exact Or.inr ⟨heq, by simp [stepCandSeq, heq]⟩
      · intro hnotexh'
        unfold nextAllocState at hnotexh' ⊢
        split
        · exact Or.inr ⟨rfl, by dsimp only; omega⟩
        · split
          · exact Or.inl (by dsimp only; omega)
          · rename_i hnotlt hnotfwd
            simp [hnotlt, hnotfwd] at hnotexh'
    · simp at halloc

private def allocIds (decs : List AllocDecision) : List Nat :=
  (decs.filter (fun d => decide (d.outcome = AllocOutcome.allocated))).map AllocDecision.id

private theorem step_preserved_config (cfg : Config) (st : AllocatorState) (req : AllocRequest) :
    (step cfg st req).1.workerId = st.workerId ∧
      (step cfg st req).1.maxSeq = st.maxSeq ∧
      (step cfg st req).2.requestId = req.requestId := by
  unfold step
  by_cases hexh : st.exhausted
  · simp [hexh]
  · simp only [hexh, Bool.false_eq_true, ↓reduceIte]
    split
    · have hf := nextAllocState_fields st
        (stepCandMs cfg st req) (stepCandSeq st (stepCandMs cfg st req))
        (stepCandMs cfg st req - cfg.epochMs)
      exact ⟨hf.1, hf.2, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

private theorem step_allocated_pack (cfg : Config) (st : AllocatorState) (req : AllocRequest)
    (halloc : (step cfg st req).2.outcome = AllocOutcome.allocated) :
    (step cfg st req).2.id =
      packId ((step cfg st req).2.timestampMs - cfg.epochMs) st.workerId (step cfg st req).2.seq ∧
      st.exhausted = false := by
  unfold step at halloc ⊢
  by_cases hexh : st.exhausted
  · simp [hexh] at halloc
  · simp only [hexh, Bool.false_eq_true, ↓reduceIte] at halloc ⊢
    split at halloc
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
      exact ⟨trivial, trivial⟩
    · simp at halloc

private theorem step_overflow_preserves_state (cfg : Config) (st : AllocatorState) (req : AllocRequest)
    (hnalloc : (step cfg st req).2.outcome ≠ AllocOutcome.allocated) :
    (step cfg st req).1 = st := by
  unfold step at hnalloc ⊢
  by_cases hexh : st.exhausted
  · simp [hexh]
  · simp only [hexh, Bool.false_eq_true, ↓reduceIte] at hnalloc ⊢
    split at hnalloc
    · simp at hnalloc
    · rename_i hcond
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem runSteps_all_allocated_ok (cfg : Config) (st : AllocatorState) (reqs : List AllocRequest)
    (hinv : StateInv cfg st) :
    let decs := (runSteps cfg st reqs).2
    (∀ d ∈ decs, d.outcome = AllocOutcome.allocated →
      d.id = packId (d.timestampMs - cfg.epochMs) st.workerId d.seq ∧
        d.timestampMs - cfg.epochMs ≤ maxRelTs ∧
        d.seq ≤ st.maxSeq ∧
        (if st.exhausted then False else st.nextMs < d.timestampMs ∨ (d.timestampMs = st.nextMs ∧ st.nextSeq ≤ d.seq))) ∧
      (allocIds decs).Pairwise (· < ·) := by
  induction reqs generalizing st with
  | nil =>
    simp [runSteps, allocIds]
  | cons req rest ih =>
    have hinv' := step_stateInv cfg st req hinv
    have hrest := ih (step cfg st req).1 hinv'
    have hpres := step_preserved_config cfg st req
    have hworker_eq : (step cfg st req).1.workerId = st.workerId := hpres.1
    have hmaxseq_eq : (step cfg st req).1.maxSeq = st.maxSeq := hpres.2.1
    simp only [runSteps]
    by_cases halloc : (step cfg st req).2.outcome = AllocOutcome.allocated
    · have hcur := step_cursor_advance cfg st req hinv halloc
      have ⟨hid_eq, hnotexh⟩ := step_allocated_pack cfg st req halloc
      constructor
      · intro d hd hdalloc
        rcases List.mem_cons.mp hd with rfl | hdrest
        · refine ⟨hid_eq, hcur.2.1, hcur.2.2.1, ?_⟩
          simp [hnotexh, hcur.2.2.2.2.2.1]
        · have hdrest' := hrest.1 d hdrest hdalloc
          refine ⟨?_, hdrest'.2.1, ?_, ?_⟩
          · rw [← hworker_eq]; exact hdrest'.1
          · rw [← hmaxseq_eq]; exact hdrest'.2.2.1
          · cases htr : (step cfg st req).1.exhausted
            · have hd_after := hdrest'.2.2.2
              simp only [htr, Bool.false_eq_true, ↓reduceIte] at hd_after
              have hcur_after := hcur.2.2.2.2.2.2 htr
              simp only [hnotexh, Bool.false_eq_true, ↓reduceIte]
              rcases hcur.2.2.2.2.2.1 with hts_gt | ⟨hts_eq, hseq_ge⟩ <;>
                rcases hcur_after with hn_gt | ⟨hn_eq, hn_s⟩ <;>
                rcases hd_after with hd_gt | ⟨hd_eq, hd_s⟩
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inr ⟨by omega, by omega⟩
            · have := hdrest'.2.2.2
              simp [htr] at this
      · simp only [allocIds, List.filter_cons, halloc, decide_true, ↓reduceIte,
          List.map_cons, List.pairwise_cons]
        refine ⟨?_, hrest.2⟩
        intro id2 hid2
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hid2
        rcases hid2 with ⟨d2, ⟨hd2mem, hd2alloc⟩, rfl⟩
        have hd2 := hrest.1 d2 hd2mem hd2alloc
        cases htr : (step cfg st req).1.exhausted
        · have hd2_rel := hd2.2.2.2
          simp only [htr, Bool.false_eq_true, ↓reduceIte] at hd2_rel
          have hcur_after := hcur.2.2.2.2.2.2 htr
          have h1 := hcur.1
          have hlex : (step cfg st req).2.timestampMs - cfg.epochMs < d2.timestampMs - cfg.epochMs ∨
              ((step cfg st req).2.timestampMs - cfg.epochMs = d2.timestampMs - cfg.epochMs ∧
                (step cfg st req).2.seq < d2.seq) := by
            rcases hcur_after with hlt | ⟨heq, hs⟩ <;> rcases hd2_rel with hlt2 | ⟨heq2, hs2⟩
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, by omega⟩
          rw [hid_eq, hd2.1, hworker_eq]
          have h_s1 : (step cfg st req).2.seq ≤ maxSeqCap := Nat.le_trans hcur.2.2.1 hinv.2.1
          have h_s2 : d2.seq ≤ maxSeqCap := by
            rw [hmaxseq_eq] at hd2
            exact Nat.le_trans hd2.2.2.1 hinv.2.1
          rcases hlex with hts | ⟨hts, hsq⟩ <;>
            unfold packId maxSeqCap workerShift tsShift at * <;> omega
        · have := hd2.2.2.2
          simp [htr] at this
    · have hnot : decide ((step cfg st req).2.outcome = AllocOutcome.allocated) = false :=
        decide_eq_false halloc
      have hstep_eq := step_overflow_preserves_state cfg st req halloc
      constructor
      · intro d hd hdalloc
        rcases List.mem_cons.mp hd with rfl | hdrest
        · exact absurd hdalloc halloc
        · have hdrest' := hrest.1 d hdrest hdalloc
          refine ⟨?_, hdrest'.2.1, ?_, ?_⟩
          · rw [← hworker_eq]; exact hdrest'.1
          · rw [← hmaxseq_eq]; exact hdrest'.2.2.1
          · rw [← hstep_eq]; exact hdrest'.2.2.2
      · simpa [allocIds, hnot] using hrest.2

private theorem runSteps_map_requestId (cfg : Config) (st : AllocatorState) (reqs : List AllocRequest) :
    (runSteps cfg st reqs).2.map AllocDecision.requestId = reqs.map AllocRequest.requestId := by
  induction reqs generalizing st with
  | nil => rfl
  | cons r rs ih => simp [runSteps, (step_preserved_config cfg st r).2.2, ih]

private theorem countOutcome_sum (decs : List AllocDecision) :
    countOutcome AllocOutcome.allocated decs + countOutcome AllocOutcome.overflow decs = decs.length := by
  induction decs with
  | nil => rfl
  | cons d ds ih =>
    cases h : d.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

theorem initState_eq (cfg : Config) :
    initState cfg =
      { workerId := Nat.min cfg.workerId maxWorkerId
        maxSeq := Nat.min cfg.maxSeq maxSeqCap
        nextMs := Nat.max cfg.initialTimeMs cfg.epochMs
        nextSeq := 0
        exhausted := false } :=
  rfl

theorem initState_bounds (cfg : Config) :
    (initState cfg).workerId ≤ maxWorkerId ∧
      (initState cfg).maxSeq ≤ maxSeqCap ∧
      cfg.epochMs ≤ (initState cfg).nextMs ∧
      (initState cfg).nextSeq ≤ (initState cfg).maxSeq := by
  simp [initState, Nat.min_le_right, Nat.le_max_right]

theorem packId_le_maxSafeInt (relTs workerId seq : Nat)
    (hts : relTs ≤ maxRelTs) (hw : workerId ≤ maxWorkerId) (hs : seq ≤ maxSeqCap) :
    packId relTs workerId seq ≤ OracleWire.maxSafeInt := by
  unfold packId maxRelTs maxWorkerId maxSeqCap workerShift tsShift OracleWire.maxSafeInt at *
  omega

theorem packId_decode (relTs workerId seq : Nat)
    (hw : workerId ≤ maxWorkerId) (hs : seq ≤ maxSeqCap) :
    packId relTs workerId seq % workerShift = seq ∧
      (packId relTs workerId seq / workerShift) % 256 = workerId ∧
      packId relTs workerId seq / tsShift = relTs := by
  unfold packId maxWorkerId maxSeqCap workerShift tsShift at *
  omega

theorem packId_strict_mono (t1 t2 w s1 s2 : Nat)
    (hs1 : s1 ≤ maxSeqCap) (hs2 : s2 ≤ maxSeqCap)
    (hlex : t1 < t2 ∨ (t1 = t2 ∧ s1 < s2)) :
    packId t1 w s1 < packId t2 w s2 := by
  unfold packId maxSeqCap workerShift tsShift at *
  rcases hlex with hlt | ⟨rfl, hsq⟩ <;> omega

theorem step_skew_uses_nextMs (cfg : Config) (st : AllocatorState) (req : AllocRequest)
    (hnotexh : st.exhausted = false)
    (hep : cfg.epochMs ≤ st.nextMs)
    (hskew : req.timestampMs ≤ st.nextMs)
    (hs : st.nextSeq ≤ st.maxSeq)
    (hrel : st.nextMs - cfg.epochMs ≤ maxRelTs) :
    (step cfg st req).2.outcome = AllocOutcome.allocated ∧
      (step cfg st req).2.timestampMs = st.nextMs ∧
      (step cfg st req).2.seq = st.nextSeq := by
  have hmin : Nat.max st.nextMs cfg.epochMs = st.nextMs := Nat.max_eq_left hep
  have hcand : Nat.max st.nextMs req.timestampMs = st.nextMs := Nat.max_eq_left hskew
  unfold step stepCandMs stepCandSeq
  simp [hnotexh, hmin, hcand, hrel, hs]

theorem step_rollover_advances_nextMs (cfg : Config) (st : AllocatorState) (req : AllocRequest)
    (hnotexh : st.exhausted = false)
    (hep : cfg.epochMs ≤ st.nextMs)
    (hskew : req.timestampMs ≤ st.nextMs)
    (hmax : st.nextSeq = st.maxSeq)
    (hlt_safe : st.nextMs < OracleWire.maxSafeInt)
    (hlt_rel : st.nextMs - cfg.epochMs < maxRelTs) :
    (step cfg st req).2.outcome = AllocOutcome.allocated ∧
      (step cfg st req).1.nextMs = st.nextMs + 1 ∧
      (step cfg st req).1.nextSeq = 0 ∧
      (step cfg st req).1.exhausted = false := by
  have hmin : Nat.max st.nextMs cfg.epochMs = st.nextMs := Nat.max_eq_left hep
  have hcand : Nat.max st.nextMs req.timestampMs = st.nextMs := Nat.max_eq_left hskew
  have hrel_le : st.nextMs - cfg.epochMs ≤ maxRelTs := Nat.le_of_lt hlt_rel
  unfold step stepCandMs stepCandSeq nextAllocState
  simp [hnotexh, hmin, hcand, hmax, hrel_le, hlt_safe, hlt_rel]

theorem step_forward_resets_seq (cfg : Config) (st : AllocatorState) (req : AllocRequest)
    (hnotexh : st.exhausted = false)
    (hep : cfg.epochMs ≤ st.nextMs)
    (hfwd : st.nextMs < req.timestampMs)
    (hrel : req.timestampMs - cfg.epochMs ≤ maxRelTs)
    (hpos : 0 < st.maxSeq) :
    (step cfg st req).2.outcome = AllocOutcome.allocated ∧
      (step cfg st req).2.timestampMs = req.timestampMs ∧
      (step cfg st req).2.seq = 0 ∧
      (step cfg st req).1.nextMs = req.timestampMs ∧
      (step cfg st req).1.nextSeq = 1 := by
  have hmin : Nat.max st.nextMs cfg.epochMs = st.nextMs := Nat.max_eq_left hep
  have hcand : Nat.max st.nextMs req.timestampMs = req.timestampMs :=
    Nat.max_eq_right (Nat.le_of_lt hfwd)
  have hne : (req.timestampMs == st.nextMs) = false := beq_false_of_ne (Nat.ne_of_gt hfwd)
  unfold step stepCandMs stepCandSeq nextAllocState
  simp [hnotexh, hmin, hcand, hne, hrel, hpos]

theorem evaluate_ids_strictly_increasing (input : SpecInput) :
    let decs := (evaluate input).decisions
    (allocIds decs).Pairwise (· < ·) ∧
      (allocIds decs).Pairwise (· ≠ ·) ∧
      (∀ d ∈ decs, d.outcome = AllocOutcome.allocated → d.id ≤ OracleWire.maxSafeInt) := by
  have hinv := initState_bounds input.config
  have hall := runSteps_all_allocated_ok input.config (initState input.config) input.requests hinv
  refine ⟨hall.2, ?_, ?_⟩
  · exact hall.2.imp (fun {a b} h => Nat.ne_of_lt h)
  · intro d hd hdalloc
    have hprops := hall.1 d hd hdalloc
    rw [hprops.1]
    exact packId_le_maxSafeInt (d.timestampMs - input.config.epochMs)
      (initState input.config).workerId d.seq hprops.2.1 hinv.1
      (Nat.le_trans hprops.2.2.1 hinv.2.1)

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).decisions.map AllocDecision.requestId =
        input.requests.map AllocRequest.requestId ∧
      (evaluate input).allocatedCount + (evaluate input).overflowCount = input.requests.length := by
  have hmap :
      (evaluate input).decisions.map AllocDecision.requestId =
        input.requests.map AllocRequest.requestId := by
    simpa [evaluate] using
      runSteps_map_requestId input.config (initState input.config) input.requests
  have hlen : (evaluate input).decisions.length = input.requests.length := by
    have h := congrArg List.length hmap
    simpa using h
  refine ⟨hmap, ?_⟩
  simpa [evaluate, ← hlen] using countOutcome_sum (evaluate input).decisions

end Specs.SnowflakeId
