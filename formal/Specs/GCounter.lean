import Lean.Data.Json
import Specs.OracleWire

namespace Specs.GCounter

open Lean (FromJson ToJson)

inductive CounterOpKind where
  | increment
  | merge
  deriving Repr, DecidableEq, FromJson, ToJson

structure CounterOp where
  op : CounterOpKind
  replica : Nat
  delta : Nat
  peer : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive StepOutcome where
  | applied
  | rejected
  deriving Repr, DecidableEq, FromJson, ToJson

structure CounterStep where
  op : CounterOpKind
  outcome : StepOutcome
  state : List Nat
  value : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  initial : List Nat
  operations : List CounterOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : List Nat
  finalValue : Nat
  steps : List CounterStep
  appliedCount : Nat
  rejectedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def getAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAt xs k

def incrementVec : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, 0, delta => Nat.min OracleWire.maxSafeInt (x + delta) :: xs
  | x :: xs, r + 1, delta => x :: incrementVec xs r delta

def merge : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => Nat.max a b :: merge as bs

def rawValue : List Nat → Nat
  | [] => 0
  | x :: xs => x + rawValue xs

def value (s : List Nat) : Nat :=
  Nat.min OracleWire.maxSafeInt (rawValue s)

def step (st : List Nat) (op : CounterOp) : List Nat × CounterStep :=
  match op.op with
  | CounterOpKind.increment =>
      if op.replica < st.length then
        let nextSt := incrementVec st op.replica op.delta
        ( nextSt
        , { op := op.op
            outcome := StepOutcome.applied
            state := nextSt
            value := value nextSt } )
      else
        ( st
        , { op := op.op
            outcome := StepOutcome.rejected
            state := st
            value := value st } )
  | CounterOpKind.merge =>
      let nextSt := merge st op.peer
      ( nextSt
      , { op := op.op
          outcome := StepOutcome.applied
          state := nextSt
          value := value nextSt } )

def runSteps (st : List Nat) : List CounterOp → List Nat × List CounterStep
  | [] => (st, [])
  | op :: rest =>
      let (st', dec) := step st op
      let (finalSt, decs) := runSteps st' rest
      (finalSt, dec :: decs)

def countOutcome (target : StepOutcome) (decs : List CounterStep) : Nat :=
  (decs.filter (fun d => decide (d.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalSt, stepList) := runSteps input.initial input.operations
  { finalState := finalSt
    finalValue := value finalSt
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

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["initial", "operations"] j
  let initJson ← OracleWire.getObjField "payload" "initial" j
  checkSafeNatArr "initial" initJson
  let opsJson ← OracleWire.getObjField "payload" "operations" j
  let opElems ← OracleWire.getArrElems "operations" opsJson
  for (item, idx) in opElems.zipIdx do
    let ctx := s!"operations[{idx}]"
    OracleWire.checkExactKeys ctx ["op", "replica", "delta", "peer"] item
    OracleWire.requireStrField ctx "op" item
    let opJson ← OracleWire.getObjField ctx "op" item
    let _ ← Lean.fromJson? (α := CounterOpKind) opJson
    checkSafeNatField ctx "replica" item
    checkSafeNatField ctx "delta" item
    let peerJson ← OracleWire.getObjField ctx "peer" item
    checkSafeNatArr s!"{ctx}.peer" peerJson
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate { initial := [2, 5, 1], operations := [] } =
      { finalState := [2, 5, 1]
        finalValue := 8
        steps := []
        appliedCount := 0
        rejectedCount := 0 } := by
  decide

example :
    evaluate
      { initial := [1, 0, 2]
        operations :=
          [ { op := CounterOpKind.increment, replica := 1, delta := 4, peer := [] }
          , { op := CounterOpKind.increment, replica := 5, delta := 3, peer := [] }
          , { op := CounterOpKind.merge, replica := 0, delta := 0, peer := [0, 7, 1] }
          , { op := CounterOpKind.merge, replica := 0, delta := 0, peer := [3, 2, 2, 5] }
          , { op := CounterOpKind.increment, replica := 3, delta := 2, peer := [] } ] } =
      { finalState := [3, 7, 2, 7]
        finalValue := 19
        steps :=
          [ { op := CounterOpKind.increment, outcome := StepOutcome.applied, state := [1, 4, 2], value := 7 }
          , { op := CounterOpKind.increment, outcome := StepOutcome.rejected, state := [1, 4, 2], value := 7 }
          , { op := CounterOpKind.merge, outcome := StepOutcome.applied, state := [1, 7, 2], value := 10 }
          , { op := CounterOpKind.merge, outcome := StepOutcome.applied, state := [3, 7, 2, 5], value := 17 }
          , { op := CounterOpKind.increment, outcome := StepOutcome.applied, state := [3, 7, 2, 7], value := 19 } ]
        appliedCount := 4
        rejectedCount := 1 } := by
  decide

example :
    evaluate
      { initial := []
        operations :=
          [ { op := CounterOpKind.increment, replica := 0, delta := 2, peer := [] }
          , { op := CounterOpKind.merge, replica := 0, delta := 0, peer := [4, 1] }
          , { op := CounterOpKind.increment, replica := 0, delta := 0, peer := [] } ] } =
      { finalState := [4, 1]
        finalValue := 5
        steps :=
          [ { op := CounterOpKind.increment, outcome := StepOutcome.rejected, state := [], value := 0 }
          , { op := CounterOpKind.merge, outcome := StepOutcome.applied, state := [4, 1], value := 5 }
          , { op := CounterOpKind.increment, outcome := StepOutcome.applied, state := [4, 1], value := 5 } ]
        appliedCount := 2
        rejectedCount := 1 } := by
  decide

example :
    evaluate
      { initial := [9007199254740990, 5]
        operations :=
          [ { op := CounterOpKind.increment, replica := 0, delta := 10, peer := [] }
          , { op := CounterOpKind.merge, replica := 0, delta := 0, peer := [1, 100] } ] } =
      { finalState := [9007199254740991, 100]
        finalValue := 9007199254740991
        steps :=
          [ { op := CounterOpKind.increment, outcome := StepOutcome.applied, state := [9007199254740991, 5], value := 9007199254740991 }
          , { op := CounterOpKind.merge, outcome := StepOutcome.applied, state := [9007199254740991, 100], value := 9007199254740991 } ]
        appliedCount := 2
        rejectedCount := 0 } := by
  simp [evaluate, runSteps, step, incrementVec, merge, value, rawValue, countOutcome, OracleWire.maxSafeInt]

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

private theorem merge_safe (a b : List Nat)
    (ha : ∀ x ∈ a, x ≤ OracleWire.maxSafeInt)
    (hb : ∀ x ∈ b, x ≤ OracleWire.maxSafeInt) :
    ∀ x ∈ merge a b, x ≤ OracleWire.maxSafeInt := by
  induction a generalizing b with
  | nil =>
    simpa [merge] using hb
  | cons x xs ih =>
    cases b with
    | nil =>
      simpa [merge] using ha
    | cons y ys =>
      intro z hz
      simp only [merge, List.mem_cons] at hz
      rcases hz with rfl | hrest
      · have hx := ha x (List.mem_cons_self ..)
        have hy := hb y (List.mem_cons_self ..)
        exact Nat.max_le.mpr ⟨hx, hy⟩
      · exact ih ys (fun w hw => ha w (List.mem_cons_of_mem x hw))
          (fun w hw => hb w (List.mem_cons_of_mem y hw)) z hrest

private theorem countOutcome_sum (decs : List CounterStep) :
    countOutcome StepOutcome.applied decs + countOutcome StepOutcome.rejected decs = decs.length := by
  induction decs with
  | nil => rfl
  | cons d ds ih =>
    cases h : d.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

theorem merge_idempotent (a : List Nat) :
    merge a a = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp [merge, ih]

theorem merge_commutative (a b : List Nat) :
    merge a b = merge b a := by
  induction a generalizing b with
  | nil =>
    cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp [merge, Nat.max_comm, ih]

theorem merge_associative (a b c : List Nat) :
    merge (merge a b) c = merge a (merge b c) := by
  induction a generalizing b c with
  | nil =>
    cases b <;> cases c <;> simp [merge]
  | cons x xs ih =>
    cases b with
    | nil =>
      cases c <;> simp [merge]
    | cons y ys =>
      cases c with
      | nil => simp [merge]
      | cons z zs =>
        simp [merge, Nat.max_assoc, ih]

theorem merge_pointwise_ge_left (a b : List Nat) (i : Nat) :
    getAt a i ≤ getAt (merge a b) i := by
  induction a generalizing b i with
  | nil =>
    simp [getAt]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp [merge]
    | cons y ys =>
      cases i with
      | zero =>
        simp [merge, getAt, Nat.le_max_left]
      | succ k =>
        simpa [merge, getAt] using ih ys k

theorem merge_pointwise_ge_right (a b : List Nat) (i : Nat) :
    getAt b i ≤ getAt (merge a b) i := by
  rw [merge_commutative]
  exact merge_pointwise_ge_left b a i

private theorem value_mono {a b : List Nat} (h : rawValue a ≤ rawValue b) : value a ≤ value b := by
  unfold value
  simp only [Nat.min_def]
  split <;> split <;> omega

theorem merge_value_monotonic (a b : List Nat) :
    rawValue a ≤ rawValue (merge a b) ∧
      rawValue b ≤ rawValue (merge a b) ∧
      value a ≤ value (merge a b) ∧
      value b ≤ value (merge a b) := by
  have hleft : ∀ x y : List Nat, rawValue x ≤ rawValue (merge x y) := by
    intro x
    induction x with
    | nil =>
      intro y
      simp [rawValue]
    | cons u us ih =>
      intro y
      cases y with
      | nil => simp [merge]
      | cons v vs =>
        have htail := ih vs
        simp only [merge, rawValue]
        exact Nat.add_le_add (Nat.le_max_left u v) htail
  have ha := hleft a b
  have hb : rawValue b ≤ rawValue (merge a b) := by
    rw [merge_commutative]
    exact hleft b a
  exact ⟨ha, hb, value_mono ha, value_mono hb⟩

theorem increment_monotonic (s : List Nat) (r d : Nat)
    (hs : ∀ x ∈ s, x ≤ OracleWire.maxSafeInt) :
    (∀ i, getAt s i ≤ getAt (incrementVec s r d) i) ∧
      rawValue s ≤ rawValue (incrementVec s r d) ∧
      value s ≤ value (incrementVec s r d) := by
  have hpw : ∀ i, getAt s i ≤ getAt (incrementVec s r d) i := by
    intro i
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
        | succ k =>
          simp [incrementVec, getAt]
      | succ r' =>
        cases i with
        | zero =>
          simp [incrementVec, getAt]
        | succ k =>
          exact ih r' (fun z hz => hs z (List.mem_cons_of_mem x hz)) k
  have hsum : rawValue s ≤ rawValue (incrementVec s r d) := by
    clear hpw
    induction s generalizing r with
    | nil => simp [incrementVec, rawValue]
    | cons x xs ih =>
      cases r with
      | zero =>
        have hx := hs x (List.mem_cons_self ..)
        simp only [incrementVec, rawValue]
        exact Nat.add_le_add_right (Nat.le_min.mpr ⟨hx, Nat.le_add_right _ _⟩) _
      | succ r' =>
        have htail := ih r' (fun z hz => hs z (List.mem_cons_of_mem x hz))
        simp only [incrementVec, rawValue]
        exact Nat.add_le_add_left htail x
  exact ⟨hpw, hsum, value_mono hsum⟩

theorem step_monotonic (st : List Nat) (op : CounterOp)
    (hs : ∀ x ∈ st, x ≤ OracleWire.maxSafeInt)
    (hpeer : ∀ x ∈ op.peer, x ≤ OracleWire.maxSafeInt) :
    (∀ x ∈ (step st op).1, x ≤ OracleWire.maxSafeInt) ∧
      (∀ i, getAt st i ≤ getAt (step st op).1 i) ∧
      value st ≤ (step st op).2.value ∧
      (step st op).2.state = (step st op).1 ∧
      (step st op).2.value = value (step st op).1 := by
  unfold step
  cases op.op
  · dsimp only
    split
    · have hinc := increment_monotonic st op.replica op.delta hs
      exact ⟨incrementVec_safe st op.replica op.delta hs, hinc.1, hinc.2.2, rfl, rfl⟩
    · exact ⟨hs, fun _ => Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
  · dsimp only
    have hm := merge_value_monotonic st op.peer
    exact ⟨merge_safe st op.peer hs hpeer, fun i => merge_pointwise_ge_left st op.peer i, hm.2.2.1, rfl, rfl⟩

private theorem runSteps_monotonic_and_len (st : List Nat) (ops : List CounterOp)
    (hs : ∀ x ∈ st, x ≤ OracleWire.maxSafeInt)
    (hops : ∀ op ∈ ops, ∀ x ∈ op.peer, x ≤ OracleWire.maxSafeInt) :
    (∀ x ∈ (runSteps st ops).1, x ≤ OracleWire.maxSafeInt) ∧
      (∀ i, getAt st i ≤ getAt (runSteps st ops).1 i) ∧
      value st ≤ value (runSteps st ops).1 ∧
      (runSteps st ops).2.length = ops.length := by
  induction ops generalizing st with
  | nil =>
    exact ⟨hs, fun _ => Nat.le_refl _, Nat.le_refl _, rfl⟩
  | cons op rest ih =>
    have hpeer : ∀ x ∈ op.peer, x ≤ OracleWire.maxSafeInt := hops op (List.mem_cons_self ..)
    have hstep := step_monotonic st op hs hpeer
    have hrest := ih (step st op).1 hstep.1 (fun o ho => hops o (List.mem_cons_of_mem op ho))
    simp only [runSteps]
    refine ⟨hrest.1, ?_, ?_, by simp [hrest.2.2.2]⟩
    · intro i
      exact Nat.le_trans (hstep.2.1 i) (hrest.2.1 i)
    · have hval : value st ≤ value (step st op).1 := by
        rw [← hstep.2.2.2.2]
        exact hstep.2.2.1
      exact Nat.le_trans hval hrest.2.2.1

theorem evaluate_monotonic_final (input : SpecInput)
    (hinit : ∀ x ∈ input.initial, x ≤ OracleWire.maxSafeInt)
    (hops : ∀ op ∈ input.operations, ∀ x ∈ op.peer, x ≤ OracleWire.maxSafeInt) :
    (∀ x ∈ (evaluate input).finalState, x ≤ OracleWire.maxSafeInt) ∧
      (∀ i, getAt input.initial i ≤ getAt (evaluate input).finalState i) ∧
      value input.initial ≤ (evaluate input).finalValue := by
  have hrun := runSteps_monotonic_and_len input.initial input.operations hinit hops
  exact ⟨hrun.1, hrun.2.1, hrun.2.2.1⟩

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).steps.length = input.operations.length ∧
      (evaluate input).appliedCount + (evaluate input).rejectedCount = input.operations.length := by
  have hlen : (evaluate input).steps.length = input.operations.length := by
    have h : ∀ st ops, (runSteps st ops).2.length = ops.length := by
      intro st ops
      induction ops generalizing st with
      | nil => rfl
      | cons op rest ih => simp [runSteps, ih]
    exact h input.initial input.operations
  refine ⟨hlen, ?_⟩
  simp only [evaluate]
  rw [countOutcome_sum]
  exact hlen

end Specs.GCounter
