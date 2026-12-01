import Lean.Data.Json
import Specs.OracleWire

namespace Specs.PnCounter

open Lean (FromJson ToJson)

inductive PnOpKind where
  | increment
  | decrement
  | merge
  deriving Repr, DecidableEq, FromJson, ToJson

structure PnState where
  p : List Nat
  n : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure PnOp where
  op : PnOpKind
  replica : Nat
  delta : Nat
  peer : PnState
  deriving Repr, DecidableEq, FromJson, ToJson

inductive StepOutcome where
  | applied
  | rejected
  deriving Repr, DecidableEq, FromJson, ToJson

structure PnStep where
  op : PnOpKind
  outcome : StepOutcome
  state : PnState
  posSum : Nat
  negSum : Nat
  isNegative : Bool
  magnitude : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  initial : PnState
  operations : List PnOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : PnState
  posSum : Nat
  negSum : Nat
  isNegative : Bool
  magnitude : Nat
  steps : List PnStep
  appliedCount : Nat
  rejectedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure PnView where
  posSum : Nat
  negSum : Nat
  isNegative : Bool
  magnitude : Nat
  deriving Repr, DecidableEq

def getAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAt xs k

def incrementVec : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, 0, delta => Nat.min OracleWire.maxSafeInt (x + delta) :: xs
  | x :: xs, r + 1, delta => x :: incrementVec xs r delta

def mergeVec : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => Nat.max a b :: mergeVec as bs

def mergeState (a b : PnState) : PnState :=
  { p := mergeVec a.p b.p
    n := mergeVec a.n b.n }

def rawSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + rawSum xs

def clampedSum (s : List Nat) : Nat :=
  Nat.min OracleWire.maxSafeInt (rawSum s)

def viewState (st : PnState) : PnView :=
  let pos := clampedSum st.p
  let neg := clampedSum st.n
  if neg > pos then
    { posSum := pos, negSum := neg, isNegative := true, magnitude := neg - pos }
  else
    { posSum := pos, negSum := neg, isNegative := false, magnitude := pos - neg }

def makeStep (op : PnOpKind) (outcome : StepOutcome) (st : PnState) : PnStep :=
  let v := viewState st
  { op := op
    outcome := outcome
    state := st
    posSum := v.posSum
    negSum := v.negSum
    isNegative := v.isNegative
    magnitude := v.magnitude }

def step (st : PnState) (op : PnOp) : PnState × PnStep :=
  match op.op with
  | PnOpKind.increment =>
      if op.replica < st.p.length then
        let nextSt := { st with p := incrementVec st.p op.replica op.delta }
        (nextSt, makeStep op.op StepOutcome.applied nextSt)
      else
        (st, makeStep op.op StepOutcome.rejected st)
  | PnOpKind.decrement =>
      if op.replica < st.n.length then
        let nextSt := { st with n := incrementVec st.n op.replica op.delta }
        (nextSt, makeStep op.op StepOutcome.applied nextSt)
      else
        (st, makeStep op.op StepOutcome.rejected st)
  | PnOpKind.merge =>
      let nextSt := mergeState st op.peer
      (nextSt, makeStep op.op StepOutcome.applied nextSt)

def runSteps (st : PnState) : List PnOp → PnState × List PnStep
  | [] => (st, [])
  | op :: rest =>
      let (st', rec) := step st op
      let (finalSt, recs) := runSteps st' rest
      (finalSt, rec :: recs)

def countOutcome (target : StepOutcome) (recs : List PnStep) : Nat :=
  (recs.filter (fun r => decide (r.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, stepList) := runSteps input.initial input.operations
  let v := viewState finalSt
  { finalState := finalSt
    posSum := v.posSum
    negSum := v.negSum
    isNegative := v.isNegative
    magnitude := v.magnitude
    steps := stepList
    appliedCount := countOutcome StepOutcome.applied stepList
    rejectedCount := countOutcome StepOutcome.rejected stepList }

private def checkSafeNatField (ctx : String) (field : String) (j : Lean.Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← Lean.fromJson? (α := Nat) val
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

private def checkSafeNatArr (ctx : String) (arrJson : Lean.Json) : Except String Unit := do
  let elems ← OracleWire.getArrElems ctx arrJson
  for (elem, idx) in elems.zipIdx do
    let n ← Lean.fromJson? (α := Nat) elem
    OracleWire.checkSafeNat s!"{ctx}[{idx}]" n

private def checkPnStateJson (ctx : String) (j : Lean.Json) : Except String Unit := do
  OracleWire.checkExactKeys ctx ["p", "n"] j
  let pJson ← OracleWire.getObjField ctx "p" j
  checkSafeNatArr s!"{ctx}.p" pJson
  let nJson ← OracleWire.getObjField ctx "n" j
  checkSafeNatArr s!"{ctx}.n" nJson

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["initial", "operations"] j
  let initJson ← OracleWire.getObjField "payload" "initial" j
  checkPnStateJson "initial" initJson
  let opsJson ← OracleWire.getObjField "payload" "operations" j
  let opElems ← OracleWire.getArrElems "operations" opsJson
  for (item, idx) in opElems.zipIdx do
    let ctx := s!"operations[{idx}]"
    OracleWire.checkExactKeys ctx ["op", "replica", "delta", "peer"] item
    OracleWire.requireStrField ctx "op" item
    let opJson ← OracleWire.getObjField ctx "op" item
    let _ ← Lean.fromJson? (α := PnOpKind) opJson
    checkSafeNatField ctx "replica" item
    checkSafeNatField ctx "delta" item
    let peerJson ← OracleWire.getObjField ctx "peer" item
    checkPnStateJson s!"{ctx}.peer" peerJson
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate { initial := { p := [5, 1], n := [2, 8] }, operations := [] } =
      { finalState := { p := [5, 1], n := [2, 8] }
        posSum := 6
        negSum := 10
        isNegative := true
        magnitude := 4
        steps := []
        appliedCount := 0
        rejectedCount := 0 } := by
  decide

example :
    evaluate
      { initial := { p := [2, 0], n := [1, 0] }
        operations :=
          [ { op := PnOpKind.increment, replica := 1, delta := 5, peer := { p := [], n := [] } }
          , { op := PnOpKind.decrement, replica := 0, delta := 9, peer := { p := [], n := [] } }
          , { op := PnOpKind.decrement, replica := 4, delta := 3, peer := { p := [], n := [] } }
          , { op := PnOpKind.merge, replica := 0, delta := 0, peer := { p := [1, 7, 2], n := [3, 1] } }
          , { op := PnOpKind.increment, replica := 2, delta := 4, peer := { p := [], n := [] } } ] } =
      { finalState := { p := [2, 7, 6], n := [10, 1] }
        posSum := 15
        negSum := 11
        isNegative := false
        magnitude := 4
        steps :=
          [ { op := PnOpKind.increment, outcome := StepOutcome.applied, state := { p := [2, 5], n := [1, 0] }, posSum := 7, negSum := 1, isNegative := false, magnitude := 6 }
          , { op := PnOpKind.decrement, outcome := StepOutcome.applied, state := { p := [2, 5], n := [10, 0] }, posSum := 7, negSum := 10, isNegative := true, magnitude := 3 }
          , { op := PnOpKind.decrement, outcome := StepOutcome.rejected, state := { p := [2, 5], n := [10, 0] }, posSum := 7, negSum := 10, isNegative := true, magnitude := 3 }
          , { op := PnOpKind.merge, outcome := StepOutcome.applied, state := { p := [2, 7, 2], n := [10, 1] }, posSum := 11, negSum := 11, isNegative := false, magnitude := 0 }
          , { op := PnOpKind.increment, outcome := StepOutcome.applied, state := { p := [2, 7, 6], n := [10, 1] }, posSum := 15, negSum := 11, isNegative := false, magnitude := 4 } ]
        appliedCount := 4
        rejectedCount := 1 } := by
  decide

example :
    evaluate
      { initial := { p := [], n := [] }
        operations :=
          [ { op := PnOpKind.increment, replica := 0, delta := 2, peer := { p := [], n := [] } }
          , { op := PnOpKind.merge, replica := 0, delta := 0, peer := { p := [1, 3], n := [5] } }
          , { op := PnOpKind.decrement, replica := 0, delta := 2, peer := { p := [], n := [] } } ] } =
      { finalState := { p := [1, 3], n := [7] }
        posSum := 4
        negSum := 7
        isNegative := true
        magnitude := 3
        steps :=
          [ { op := PnOpKind.increment, outcome := StepOutcome.rejected, state := { p := [], n := [] }, posSum := 0, negSum := 0, isNegative := false, magnitude := 0 }
          , { op := PnOpKind.merge, outcome := StepOutcome.applied, state := { p := [1, 3], n := [5] }, posSum := 4, negSum := 5, isNegative := true, magnitude := 1 }
          , { op := PnOpKind.decrement, outcome := StepOutcome.applied, state := { p := [1, 3], n := [7] }, posSum := 4, negSum := 7, isNegative := true, magnitude := 3 } ]
        appliedCount := 2
        rejectedCount := 1 } := by
  decide

example :
    evaluate
      { initial := { p := [9007199254740990, 4], n := [10] }
        operations :=
          [ { op := PnOpKind.increment, replica := 0, delta := 5, peer := { p := [], n := [] } }
          , { op := PnOpKind.decrement, replica := 0, delta := 2, peer := { p := [], n := [] } } ] } =
      { finalState := { p := [9007199254740991, 4], n := [12] }
        posSum := 9007199254740991
        negSum := 12
        isNegative := false
        magnitude := 9007199254740979
        steps :=
          [ { op := PnOpKind.increment, outcome := StepOutcome.applied, state := { p := [9007199254740991, 4], n := [10] }, posSum := 9007199254740991, negSum := 10, isNegative := false, magnitude := 9007199254740981 }
          , { op := PnOpKind.decrement, outcome := StepOutcome.applied, state := { p := [9007199254740991, 4], n := [12] }, posSum := 9007199254740991, negSum := 12, isNegative := false, magnitude := 9007199254740979 } ]
        appliedCount := 2
        rejectedCount := 0 } := by
  simp [evaluate, runSteps, step, makeStep, viewState, incrementVec, clampedSum, rawSum, countOutcome, OracleWire.maxSafeInt]

private theorem incrementVec_safe (s : List Nat) (r d : Nat)
    (hs : ∀ x ∈ s, x ≤ OracleWire.maxSafeInt) :
    ∀ x ∈ incrementVec s r d, x ≤ OracleWire.maxSafeInt := by
  induction s generalizing r with
  | nil =>
    intro x hx
    simp [incrementVec] at hx
  | cons y ys ih =>
    cases r with
    | zero =>
      intro x hx
      simp only [incrementVec, List.mem_cons] at hx
      rcases hx with rfl | hys
      · exact Nat.min_le_left _ _
      · exact hs x (List.mem_cons_of_mem y hys)
    | succ r' =>
      intro x hx
      simp only [incrementVec, List.mem_cons] at hx
      rcases hx with rfl | hys
      · exact hs x (List.mem_cons_self ..)
      · exact ih r' (fun z hz => hs z (List.mem_cons_of_mem y hz)) x hys

private theorem mergeVec_safe (a b : List Nat)
    (ha : ∀ x ∈ a, x ≤ OracleWire.maxSafeInt)
    (hb : ∀ x ∈ b, x ≤ OracleWire.maxSafeInt) :
    ∀ x ∈ mergeVec a b, x ≤ OracleWire.maxSafeInt := by
  induction a generalizing b with
  | nil =>
    simpa [mergeVec] using hb
  | cons x xs ih =>
    cases b with
    | nil =>
      simpa [mergeVec] using ha
    | cons y ys =>
      intro z hz
      simp only [mergeVec, List.mem_cons] at hz
      rcases hz with rfl | hrest
      · exact Nat.max_le.mpr ⟨ha x (List.mem_cons_self ..), hb y (List.mem_cons_self ..)⟩
      · exact ih ys (fun w hw => ha w (List.mem_cons_of_mem x hw))
          (fun w hw => hb w (List.mem_cons_of_mem y hw)) z hrest

private theorem mergeVec_idempotent (a : List Nat) :
    mergeVec a a = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [mergeVec, ih]

private theorem mergeVec_commutative (a b : List Nat) :
    mergeVec a b = mergeVec b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp [mergeVec, Nat.max_comm, ih]

private theorem mergeVec_associative (a b c : List Nat) :
    mergeVec (mergeVec a b) c = mergeVec a (mergeVec b c) := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp [mergeVec]
  | cons x xs ih =>
    cases b with
    | nil => cases c <;> simp [mergeVec]
    | cons y ys =>
      cases c with
      | nil => simp [mergeVec]
      | cons z zs => simp [mergeVec, Nat.max_assoc, ih]

theorem merge_idempotent (s : PnState) :
    mergeState s s = s := by
  cases s
  simp [mergeState, mergeVec_idempotent]

theorem merge_commutative (a b : PnState) :
    mergeState a b = mergeState b a := by
  cases a
  cases b
  simp [mergeState, mergeVec_commutative]

theorem merge_associative (a b c : PnState) :
    mergeState (mergeState a b) c = mergeState a (mergeState b c) := by
  cases a
  cases b
  cases c
  simp [mergeState, mergeVec_associative]

theorem viewState_spec (s : PnState) :
    let v := viewState s
    (v.isNegative = true ↔ v.negSum > v.posSum) ∧
      v.magnitude = (if v.negSum > v.posSum then v.negSum - v.posSum else v.posSum - v.negSum) ∧
      v.posSum ≤ OracleWire.maxSafeInt ∧
      v.negSum ≤ OracleWire.maxSafeInt ∧
      v.magnitude ≤ OracleWire.maxSafeInt := by
  dsimp only [viewState, clampedSum]
  have hpos : Nat.min OracleWire.maxSafeInt (rawSum s.p) ≤ OracleWire.maxSafeInt := Nat.min_le_left _ _
  have hneg : Nat.min OracleWire.maxSafeInt (rawSum s.n) ≤ OracleWire.maxSafeInt := Nat.min_le_left _ _
  by_cases hgt : Nat.min OracleWire.maxSafeInt (rawSum s.n) > Nat.min OracleWire.maxSafeInt (rawSum s.p)
  · simp [hgt]
    omega
  · simp [hgt]
    omega

private theorem incrementVec_pointwise (s : List Nat) (r d i : Nat)
    (hs : ∀ x ∈ s, x ≤ OracleWire.maxSafeInt) :
    getAt s i ≤ getAt (incrementVec s r d) i := by
  induction s generalizing r i with
  | nil => simp [incrementVec, getAt]
  | cons x xs ih =>
    cases r with
    | zero =>
      cases i with
      | zero =>
        have hx := hs x (List.mem_cons_self ..)
        simp only [incrementVec, getAt]
        exact Nat.le_min.mpr ⟨hx, Nat.le_add_right _ _⟩
      | succ k => simp [incrementVec, getAt]
    | succ r' =>
      cases i with
      | zero => simp [incrementVec, getAt]
      | succ k => exact ih r' k (fun z hz => hs z (List.mem_cons_of_mem x hz))

private theorem mergeVec_pointwise_left (a b : List Nat) (i : Nat) :
    getAt a i ≤ getAt (mergeVec a b) i := by
  induction a generalizing b i with
  | nil => simp [getAt]
  | cons x xs ih =>
    cases b with
    | nil => simp [mergeVec]
    | cons y ys =>
      cases i with
      | zero => simp [mergeVec, getAt, Nat.le_max_left]
      | succ k => simpa [mergeVec, getAt] using ih ys k

private theorem clampedSum_mono {a b : List Nat} (h : rawSum a ≤ rawSum b) :
    clampedSum a ≤ clampedSum b := by
  unfold clampedSum
  simp only [Nat.min_def]
  split <;> split <;> omega

private theorem incrementVec_rawSum (s : List Nat) (r d : Nat)
    (hs : ∀ x ∈ s, x ≤ OracleWire.maxSafeInt) :
    rawSum s ≤ rawSum (incrementVec s r d) := by
  induction s generalizing r with
  | nil => simp [incrementVec, rawSum]
  | cons x xs ih =>
    cases r with
    | zero =>
      have hx := hs x (List.mem_cons_self ..)
      simp only [incrementVec, rawSum]
      exact Nat.add_le_add_right (Nat.le_min.mpr ⟨hx, Nat.le_add_right _ _⟩) _
    | succ r' =>
      have htail := ih r' (fun z hz => hs z (List.mem_cons_of_mem x hz))
      simp only [incrementVec, rawSum]
      exact Nat.add_le_add_left htail x

private theorem mergeVec_rawSum_left (a b : List Nat) :
    rawSum a ≤ rawSum (mergeVec a b) := by
  induction a generalizing b with
  | nil => simp [rawSum]
  | cons x xs ih =>
    cases b with
    | nil => simp [mergeVec]
    | cons y ys =>
      simp only [mergeVec, rawSum]
      exact Nat.add_le_add (Nat.le_max_left x y) (ih ys)

def SafeState (st : PnState) : Prop :=
  (∀ x ∈ st.p, x ≤ OracleWire.maxSafeInt) ∧
    (∀ x ∈ st.n, x ≤ OracleWire.maxSafeInt)

theorem step_monotonic (st : PnState) (op : PnOp)
    (hs : SafeState st) (hpeer : SafeState op.peer) :
    SafeState (step st op).1 ∧
      (∀ i, getAt st.p i ≤ getAt (step st op).1.p i) ∧
      (∀ i, getAt st.n i ≤ getAt (step st op).1.n i) ∧
      clampedSum st.p ≤ (step st op).2.posSum ∧
      clampedSum st.n ≤ (step st op).2.negSum := by
  unfold step
  cases op.op
  · dsimp only
    split
    · refine ⟨⟨incrementVec_safe st.p op.replica op.delta hs.1, hs.2⟩,
        fun i => incrementVec_pointwise st.p op.replica op.delta i hs.1,
        fun _ => Nat.le_refl _, ?_, ?_⟩
      · have hview := viewState_spec { st with p := incrementVec st.p op.replica op.delta }
        have hpos : (makeStep PnOpKind.increment StepOutcome.applied
          { st with p := incrementVec st.p op.replica op.delta }).posSum =
          clampedSum (incrementVec st.p op.replica op.delta) := by
          simp [makeStep, viewState]
          split <;> rfl
        rw [hpos]
        exact clampedSum_mono (incrementVec_rawSum st.p op.replica op.delta hs.1)
      · have hneg : (makeStep PnOpKind.increment StepOutcome.applied
          { st with p := incrementVec st.p op.replica op.delta }).negSum = clampedSum st.n := by
          simp [makeStep, viewState]
          split <;> rfl
        rw [hneg]
        exact Nat.le_refl _
    · have hpos : (makeStep PnOpKind.increment StepOutcome.rejected st).posSum = clampedSum st.p := by
        simp [makeStep, viewState]; split <;> rfl
      have hneg : (makeStep PnOpKind.increment StepOutcome.rejected st).negSum = clampedSum st.n := by
        simp [makeStep, viewState]; split <;> rfl
      exact ⟨hs, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
        by rw [hpos]; exact Nat.le_refl _, by rw [hneg]; exact Nat.le_refl _⟩
  · dsimp only
    split
    · refine ⟨⟨hs.1, incrementVec_safe st.n op.replica op.delta hs.2⟩,
        fun _ => Nat.le_refl _,
        fun i => incrementVec_pointwise st.n op.replica op.delta i hs.2, ?_, ?_⟩
      · have hpos : (makeStep PnOpKind.decrement StepOutcome.applied
          { st with n := incrementVec st.n op.replica op.delta }).posSum = clampedSum st.p := by
          simp [makeStep, viewState]; split <;> rfl
        rw [hpos]
        exact Nat.le_refl _
      · have hneg : (makeStep PnOpKind.decrement StepOutcome.applied
          { st with n := incrementVec st.n op.replica op.delta }).negSum =
          clampedSum (incrementVec st.n op.replica op.delta) := by
          simp [makeStep, viewState]; split <;> rfl
        rw [hneg]
        exact clampedSum_mono (incrementVec_rawSum st.n op.replica op.delta hs.2)
    · have hpos : (makeStep PnOpKind.decrement StepOutcome.rejected st).posSum = clampedSum st.p := by
        simp [makeStep, viewState]; split <;> rfl
      have hneg : (makeStep PnOpKind.decrement StepOutcome.rejected st).negSum = clampedSum st.n := by
        simp [makeStep, viewState]; split <;> rfl
      exact ⟨hs, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
        by rw [hpos]; exact Nat.le_refl _, by rw [hneg]; exact Nat.le_refl _⟩
  · dsimp only
    have hpos : (makeStep PnOpKind.merge StepOutcome.applied (mergeState st op.peer)).posSum =
      clampedSum (mergeVec st.p op.peer.p) := by
      simp [makeStep, viewState, mergeState]; split <;> rfl
    have hneg : (makeStep PnOpKind.merge StepOutcome.applied (mergeState st op.peer)).negSum =
      clampedSum (mergeVec st.n op.peer.n) := by
      simp [makeStep, viewState, mergeState]; split <;> rfl
    refine ⟨⟨mergeVec_safe st.p op.peer.p hs.1 hpeer.1,
        mergeVec_safe st.n op.peer.n hs.2 hpeer.2⟩,
      fun i => mergeVec_pointwise_left st.p op.peer.p i,
      fun i => mergeVec_pointwise_left st.n op.peer.n i,
      ?_, ?_⟩
    · rw [hpos]; exact clampedSum_mono (mergeVec_rawSum_left st.p op.peer.p)
    · rw [hneg]; exact clampedSum_mono (mergeVec_rawSum_left st.n op.peer.n)

private theorem countOutcome_sum (recs : List PnStep) :
    countOutcome StepOutcome.applied recs + countOutcome StepOutcome.rejected recs = recs.length := by
  induction recs with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

private theorem runSteps_len (st : PnState) (ops : List PnOp) :
    (runSteps st ops).2.length = ops.length := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih => simp [runSteps, ih]

theorem evaluate_invariants (input : SpecInput) :
    (evaluate input).steps.length = input.operations.length ∧
      (evaluate input).appliedCount + (evaluate input).rejectedCount = input.operations.length ∧
      ((evaluate input).isNegative = true ↔ (evaluate input).negSum > (evaluate input).posSum) ∧
      (evaluate input).magnitude =
        (if (evaluate input).negSum > (evaluate input).posSum
         then (evaluate input).negSum - (evaluate input).posSum
         else (evaluate input).posSum - (evaluate input).negSum) := by
  have hlen : (evaluate input).steps.length = input.operations.length :=
    runSteps_len input.initial input.operations
  have hcount : (evaluate input).appliedCount + (evaluate input).rejectedCount = input.operations.length := by
    simp only [evaluate]
    rw [countOutcome_sum]
    exact runSteps_len input.initial input.operations
  have hview := viewState_spec (runSteps input.initial input.operations).1
  refine ⟨hlen, hcount, ?_, ?_⟩
  · simpa [evaluate] using hview.1
  · simpa [evaluate] using hview.2.1

end Specs.PnCounter
