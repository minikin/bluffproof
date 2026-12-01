import Lean.Data.Json
import Specs.OracleWire

namespace Specs.TwoPhaseSet

open Lean (FromJson ToJson)

inductive SetOpKind where
  | add
  | remove
  | lookup
  | merge
  deriving Repr, DecidableEq, FromJson, ToJson

structure TwoPhaseState where
  addSet : List Nat
  removeSet : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SetOp where
  op : SetOpKind
  element : Nat
  peer : TwoPhaseState
  deriving Repr, DecidableEq, FromJson, ToJson

structure SetStep where
  op : SetOpKind
  element : Nat
  present : Bool
  activeCount : Nat
  state : TwoPhaseState
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  initial : TwoPhaseState
  operations : List SetOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : TwoPhaseState
  elements : List Nat
  size : Nat
  steps : List SetStep
  addCount : Nat
  removeCount : Nat
  lookupTrueCount : Nat
  lookupFalseCount : Nat
  mergeCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def contains : List Nat → Nat → Bool
  | [], _ => false
  | y :: ys, x => (y == x) || contains ys x

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSorted x ys

def normalizeSet : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (normalizeSet xs)

def normalizeState (st : TwoPhaseState) : TwoPhaseState :=
  { addSet := normalizeSet st.addSet
    removeSet := normalizeSet st.removeSet }

def unionSet (a b : List Nat) : List Nat :=
  a.foldr insertSorted (normalizeSet b)

def mergeState (a b : TwoPhaseState) : TwoPhaseState :=
  { addSet := unionSet a.addSet b.addSet
    removeSet := unionSet a.removeSet b.removeSet }

def lookup (st : TwoPhaseState) (e : Nat) : Bool :=
  contains st.addSet e && !contains st.removeSet e

def visibleElements (st : TwoPhaseState) : List Nat :=
  (normalizeSet st.addSet).filter (fun e => !contains st.removeSet e)

def makeStep (op : SetOpKind) (element : Nat) (st : TwoPhaseState) : SetStep :=
  { op := op
    element := element
    present := lookup st element
    activeCount := (visibleElements st).length
    state := st }

def step (st : TwoPhaseState) (op : SetOp) : TwoPhaseState × SetStep :=
  match op.op with
  | SetOpKind.add =>
      let nextSt := { st with addSet := insertSorted op.element st.addSet }
      (nextSt, makeStep op.op op.element nextSt)
  | SetOpKind.remove =>
      let nextSt := { st with removeSet := insertSorted op.element st.removeSet }
      (nextSt, makeStep op.op op.element nextSt)
  | SetOpKind.lookup =>
      (st, makeStep op.op op.element st)
  | SetOpKind.merge =>
      let nextSt := mergeState st op.peer
      (nextSt, makeStep op.op op.element nextSt)

def runSteps (st : TwoPhaseState) : List SetOp → TwoPhaseState × List SetStep
  | [] => (st, [])
  | op :: rest =>
      let (st', rec) := step st op
      let (finalSt, recs) := runSteps st' rest
      (finalSt, rec :: recs)

def countOp (target : SetOpKind) (recs : List SetStep) : Nat :=
  (recs.filter (fun r => decide (r.op = target))).length

def countLookup (wantPresent : Bool) (recs : List SetStep) : Nat :=
  (recs.filter (fun r => decide (r.op = SetOpKind.lookup) && (r.present == wantPresent))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let init := normalizeState input.initial
  let (finalSt, stepList) := runSteps init input.operations
  let elems := visibleElements finalSt
  { finalState := finalSt
    elements := elems
    size := elems.length
    steps := stepList
    addCount := countOp SetOpKind.add stepList
    removeCount := countOp SetOpKind.remove stepList
    lookupTrueCount := countLookup true stepList
    lookupFalseCount := countLookup false stepList
    mergeCount := countOp SetOpKind.merge stepList }

private def checkSafeNatArr (ctx : String) (arrJson : Lean.Json) : Except String Unit := do
  let elems ← OracleWire.getArrElems ctx arrJson
  for (elem, idx) in elems.zipIdx do
    let n ← Lean.fromJson? (α := Nat) elem
    OracleWire.checkSafeNat s!"{ctx}[{idx}]" n

private def checkTwoPhaseStateJson (ctx : String) (j : Lean.Json) : Except String Unit := do
  OracleWire.checkExactKeys ctx ["addSet", "removeSet"] j
  let addJson ← OracleWire.getObjField ctx "addSet" j
  checkSafeNatArr s!"{ctx}.addSet" addJson
  let remJson ← OracleWire.getObjField ctx "removeSet" j
  checkSafeNatArr s!"{ctx}.removeSet" remJson

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["initial", "operations"] j
  let initJson ← OracleWire.getObjField "payload" "initial" j
  checkTwoPhaseStateJson "initial" initJson
  let opsJson ← OracleWire.getObjField "payload" "operations" j
  let opElems ← OracleWire.getArrElems "operations" opsJson
  for (item, idx) in opElems.zipIdx do
    let ctx := s!"operations[{idx}]"
    OracleWire.checkExactKeys ctx ["op", "element", "peer"] item
    OracleWire.requireStrField ctx "op" item
    let opJson ← OracleWire.getObjField ctx "op" item
    let _ ← Lean.fromJson? (α := SetOpKind) opJson
    let elemJson ← OracleWire.getObjField ctx "element" item
    let elemVal ← Lean.fromJson? (α := Nat) elemJson
    OracleWire.checkSafeNat s!"{ctx}.element" elemVal
    let peerJson ← OracleWire.getObjField ctx "peer" item
    checkTwoPhaseStateJson s!"{ctx}.peer" peerJson
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { initial := { addSet := [5, 2, 5, 1], removeSet := [2, 9] }
        operations := [] } =
      { finalState := { addSet := [1, 2, 5], removeSet := [2, 9] }
        elements := [1, 5]
        size := 2
        steps := []
        addCount := 0
        removeCount := 0
        lookupTrueCount := 0
        lookupFalseCount := 0
        mergeCount := 0 } := by
  decide

example :
    evaluate
      { initial := { addSet := [10], removeSet := [] }
        operations :=
          [ { op := SetOpKind.add, element := 20, peer := { addSet := [], removeSet := [] } }
          , { op := SetOpKind.lookup, element := 20, peer := { addSet := [], removeSet := [] } }
          , { op := SetOpKind.remove, element := 20, peer := { addSet := [], removeSet := [] } }
          , { op := SetOpKind.add, element := 20, peer := { addSet := [], removeSet := [] } }
          , { op := SetOpKind.lookup, element := 20, peer := { addSet := [], removeSet := [] } }
          , { op := SetOpKind.merge, element := 20, peer := { addSet := [20, 30], removeSet := [10] } }
          , { op := SetOpKind.lookup, element := 30, peer := { addSet := [], removeSet := [] } } ] } =
      { finalState := { addSet := [10, 20, 30], removeSet := [10, 20] }
        elements := [30]
        size := 1
        steps :=
          [ { op := SetOpKind.add, element := 20, present := true, activeCount := 2, state := { addSet := [10, 20], removeSet := [] } }
          , { op := SetOpKind.lookup, element := 20, present := true, activeCount := 2, state := { addSet := [10, 20], removeSet := [] } }
          , { op := SetOpKind.remove, element := 20, present := false, activeCount := 1, state := { addSet := [10, 20], removeSet := [20] } }
          , { op := SetOpKind.add, element := 20, present := false, activeCount := 1, state := { addSet := [10, 20], removeSet := [20] } }
          , { op := SetOpKind.lookup, element := 20, present := false, activeCount := 1, state := { addSet := [10, 20], removeSet := [20] } }
          , { op := SetOpKind.merge, element := 20, present := false, activeCount := 1, state := { addSet := [10, 20, 30], removeSet := [10, 20] } }
          , { op := SetOpKind.lookup, element := 30, present := true, activeCount := 1, state := { addSet := [10, 20, 30], removeSet := [10, 20] } } ]
        addCount := 2
        removeCount := 1
        lookupTrueCount := 2
        lookupFalseCount := 1
        mergeCount := 1 } := by
  decide

example :
    evaluate
      { initial := { addSet := [], removeSet := [] }
        operations :=
          [ { op := SetOpKind.remove, element := 7, peer := { addSet := [], removeSet := [] } }
          , { op := SetOpKind.add, element := 7, peer := { addSet := [], removeSet := [] } }
          , { op := SetOpKind.lookup, element := 7, peer := { addSet := [], removeSet := [] } }
          , { op := SetOpKind.add, element := 3, peer := { addSet := [], removeSet := [] } } ] } =
      { finalState := { addSet := [3, 7], removeSet := [7] }
        elements := [3]
        size := 1
        steps :=
          [ { op := SetOpKind.remove, element := 7, present := false, activeCount := 0, state := { addSet := [], removeSet := [7] } }
          , { op := SetOpKind.add, element := 7, present := false, activeCount := 0, state := { addSet := [7], removeSet := [7] } }
          , { op := SetOpKind.lookup, element := 7, present := false, activeCount := 0, state := { addSet := [7], removeSet := [7] } }
          , { op := SetOpKind.add, element := 3, present := true, activeCount := 1, state := { addSet := [3, 7], removeSet := [7] } } ]
        addCount := 2
        removeCount := 1
        lookupTrueCount := 0
        lookupFalseCount := 1
        mergeCount := 0 } := by
  decide

example :
    evaluate
      { initial := { addSet := [9007199254740991, 0], removeSet := [] }
        operations :=
          [ { op := SetOpKind.lookup, element := 9007199254740991, peer := { addSet := [], removeSet := [] } }
          , { op := SetOpKind.merge, element := 9007199254740991, peer := { addSet := [1], removeSet := [9007199254740991] } }
          , { op := SetOpKind.lookup, element := 9007199254740991, peer := { addSet := [], removeSet := [] } } ] } =
      { finalState := { addSet := [0, 1, 9007199254740991], removeSet := [9007199254740991] }
        elements := [0, 1]
        size := 2
        steps :=
          [ { op := SetOpKind.lookup, element := 9007199254740991, present := true, activeCount := 2, state := { addSet := [0, 9007199254740991], removeSet := [] } }
          , { op := SetOpKind.merge, element := 9007199254740991, present := false, activeCount := 2, state := { addSet := [0, 1, 9007199254740991], removeSet := [9007199254740991] } }
          , { op := SetOpKind.lookup, element := 9007199254740991, present := false, activeCount := 2, state := { addSet := [0, 1, 9007199254740991], removeSet := [9007199254740991] } } ]
        addCount := 0
        removeCount := 0
        lookupTrueCount := 1
        lookupFalseCount := 1
        mergeCount := 1 } := by
  decide

inductive StrictSorted : List Nat → Prop where
  | nil : StrictSorted []
  | cons (x : Nat) (xs : List Nat) : (∀ y ∈ xs, x < y) → StrictSorted xs → StrictSorted (x :: xs)

private theorem contains_iff_mem (xs : List Nat) (x : Nat) :
    contains xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [contains]
  | cons y ys ih =>
    simp only [contains, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]
    constructor
    · intro h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h
    · intro h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h

private theorem mem_insertSorted (x z : Nat) (xs : List Nat) :
    z ∈ insertSorted x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil =>
    simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hlt : x < y
    · simp [hlt, List.mem_cons]
    · by_cases heq : x = y
      · subst heq
        simp [hlt, List.mem_cons]
      · have hne : (x == y) = false := beq_false_of_ne heq
        simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, List.mem_cons, ih]
        constructor
        · intro h
          rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · intro h
          rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

private theorem insertSorted_strictSorted (x : Nat) (xs : List Nat) (h : StrictSorted xs) :
    StrictSorted (insertSorted x xs) := by
  induction h with
  | nil =>
    exact StrictSorted.cons x [] (fun _ hz => by simp at hz) StrictSorted.nil
  | @cons y ys hy hys ih =>
    simp only [insertSorted]
    by_cases hlt : x < y
    · simp only [hlt, ↓reduceIte]
      refine StrictSorted.cons x (y :: ys) ?_ (StrictSorted.cons y ys hy hys)
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hlt
      · exact Nat.lt_trans hlt (hy z hz)
    · by_cases heq : x = y
      · have hbeq : (x == y) = true := beq_iff_eq.mpr heq
        simp only [hlt, ↓reduceIte, hbeq]
        exact StrictSorted.cons y ys hy hys
      · have hbeq : (x == y) = false := beq_false_of_ne heq
        have hyx : y < x := by omega
        simp only [hlt, ↓reduceIte, hbeq, Bool.false_eq_true]
        refine StrictSorted.cons y (insertSorted x ys) ?_ ih
        intro z hz
        rw [mem_insertSorted] at hz
        rcases hz with rfl | hz
        · exact hyx
        · exact hy z hz

private theorem strictSorted_ext {l1 l2 : List Nat}
    (h1 : StrictSorted l1) (h2 : StrictSorted l2)
    (hext : ∀ z, z ∈ l1 ↔ z ∈ l2) : l1 = l2 := by
  induction h1 generalizing l2 with
  | nil =>
    cases h2 with
    | nil => rfl
    | cons y ys _ _ =>
      have := (hext y).mpr (List.mem_cons_self ..)
      simp at this
  | @cons x xs hx hxs ih =>
    cases h2 with
    | nil =>
      have := (hext x).mp (List.mem_cons_self ..)
      simp at this
    | @cons y ys hy hys =>
      have hxy : x = y := by
        have hx_in : x ∈ y :: ys := (hext x).mp (List.mem_cons_self ..)
        have hy_in : y ∈ x :: xs := (hext y).mpr (List.mem_cons_self ..)
        simp only [List.mem_cons] at hx_in hy_in
        rcases hx_in with rfl | hx_ys
        · rfl
        · rcases hy_in with rfl | hy_xs
          · rfl
          · have h1 := hy x hx_ys
            have h2 := hx y hy_xs
            omega
      subst hxy
      congr 1
      apply ih hys
      intro z
      constructor
      · intro hz
        have hmem : z ∈ x :: ys := (hext z).mp (List.mem_cons_of_mem x hz)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · have := hx z hz; omega
        · exact hmem
      · intro hz
        have hmem : z ∈ x :: xs := (hext z).mpr (List.mem_cons_of_mem x hz)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · have := hy z hz; omega
        · exact hmem

private theorem normalizeSet_strictSorted (xs : List Nat) :
    StrictSorted (normalizeSet xs) := by
  induction xs with
  | nil => exact StrictSorted.nil
  | cons x xs ih => exact insertSorted_strictSorted x (normalizeSet xs) ih

private theorem mem_normalizeSet (xs : List Nat) (z : Nat) :
    z ∈ normalizeSet xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [normalizeSet]
  | cons x xs ih =>
    simp only [normalizeSet, mem_insertSorted, List.mem_cons, ih]

private theorem foldr_insertSorted_strictSorted (a acc : List Nat) (hacc : StrictSorted acc) :
    StrictSorted (a.foldr insertSorted acc) := by
  induction a with
  | nil => exact hacc
  | cons x xs ih => exact insertSorted_strictSorted x (xs.foldr insertSorted acc) ih

private theorem mem_foldr_insertSorted (a acc : List Nat) (z : Nat) :
    z ∈ a.foldr insertSorted acc ↔ z ∈ a ∨ z ∈ acc := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, mem_insertSorted, List.mem_cons, ih]
    constructor
    · intro h
      rcases h with rfl | hxs | hacc
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hxs)
      · exact Or.inr hacc
    · intro h
      rcases h with (rfl | hxs) | hacc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxs)
      · exact Or.inr (Or.inr hacc)

private theorem unionSet_strictSorted (a b : List Nat) :
    StrictSorted (unionSet a b) :=
  foldr_insertSorted_strictSorted a (normalizeSet b) (normalizeSet_strictSorted b)

private theorem mem_unionSet (a b : List Nat) (z : Nat) :
    z ∈ unionSet a b ↔ z ∈ a ∨ z ∈ b := by
  simp only [unionSet, mem_foldr_insertSorted, mem_normalizeSet]

private theorem filter_strictSorted (p : Nat → Bool) (xs : List Nat) (h : StrictSorted xs) :
    StrictSorted (xs.filter p) := by
  induction h with
  | nil => exact StrictSorted.nil
  | @cons x xs hx hxs ih =>
    simp only [List.filter_cons]
    cases p x
    · exact ih
    · refine StrictSorted.cons x (xs.filter p) ?_ ih
      intro y hy
      rw [List.mem_filter] at hy
      exact hx y hy.1

theorem merge_idempotent (s : TwoPhaseState) :
    mergeState s s = normalizeState s := by
  cases s with
  | mk addS remS =>
    simp only [mergeState, normalizeState]
    congr 1
    · exact strictSorted_ext (unionSet_strictSorted addS addS) (normalizeSet_strictSorted addS)
        (fun z => by simp [mem_unionSet, mem_normalizeSet])
    · exact strictSorted_ext (unionSet_strictSorted remS remS) (normalizeSet_strictSorted remS)
        (fun z => by simp [mem_unionSet, mem_normalizeSet])

theorem merge_commutative (a b : TwoPhaseState) :
    mergeState a b = mergeState b a := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      simp only [mergeState]
      congr 1
      · exact strictSorted_ext (unionSet_strictSorted a1 b1) (unionSet_strictSorted b1 a1)
          (fun z => by simp [mem_unionSet, or_comm])
      · exact strictSorted_ext (unionSet_strictSorted a2 b2) (unionSet_strictSorted b2 a2)
          (fun z => by simp [mem_unionSet, or_comm])

theorem merge_associative (a b c : TwoPhaseState) :
    mergeState (mergeState a b) c = mergeState a (mergeState b c) := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      cases c with
      | mk c1 c2 =>
        simp only [mergeState]
        congr 1
        · exact strictSorted_ext
            (unionSet_strictSorted (unionSet a1 b1) c1)
            (unionSet_strictSorted a1 (unionSet b1 c1))
            (fun z => by simp [mem_unionSet, or_assoc])
        · exact strictSorted_ext
            (unionSet_strictSorted (unionSet a2 b2) c2)
            (unionSet_strictSorted a2 (unionSet b2 c2))
            (fun z => by simp [mem_unionSet, or_assoc])

theorem lookup_true_iff (st : TwoPhaseState) (e : Nat) :
    lookup st e = true ↔ e ∈ st.addSet ∧ e ∉ st.removeSet := by
  simp only [lookup, Bool.and_eq_true, Bool.not_eq_true', contains_iff_mem]
  constructor
  · rintro ⟨ha, hr⟩
    refine ⟨ha, ?_⟩
    intro hmem
    have : contains st.removeSet e = true := (contains_iff_mem st.removeSet e).mpr hmem
    rw [this] at hr
    cases hr
  · rintro ⟨ha, hr⟩
    refine ⟨ha, ?_⟩
    cases h : contains st.removeSet e
    · rfl
    · exact False.elim (hr ((contains_iff_mem st.removeSet e).mp h))

theorem lookup_false_of_tombstone (st : TwoPhaseState) (e : Nat)
    (h : e ∈ st.removeSet) : lookup st e = false := by
  cases hl : lookup st e
  · rfl
  · have := (lookup_true_iff st e).mp hl
    exact False.elim (this.2 h)

theorem tombstone_preserved_by_merge (a b : TwoPhaseState) (e : Nat)
    (h : e ∈ a.removeSet ∨ e ∈ b.removeSet) :
    e ∈ (mergeState a b).removeSet ∧ lookup (mergeState a b) e = false := by
  have hmem : e ∈ (mergeState a b).removeSet := (mem_unionSet a.removeSet b.removeSet e).mpr h
  exact ⟨hmem, lookup_false_of_tombstone (mergeState a b) e hmem⟩

private theorem step_preserves_tombstone (st : TwoPhaseState) (op : SetOp) (e : Nat)
    (h : e ∈ st.removeSet) : e ∈ (step st op).1.removeSet := by
  unfold step
  cases op.op
  · exact h
  · exact (mem_insertSorted op.element e st.removeSet).mpr (Or.inr h)
  · exact h
  · exact (mem_unionSet st.removeSet op.peer.removeSet e).mpr (Or.inl h)

theorem tombstone_permanent_across_trace (st : TwoPhaseState) (ops : List SetOp) (e : Nat)
    (h : e ∈ st.removeSet) :
    e ∈ (runSteps st ops).1.removeSet ∧ lookup (runSteps st ops).1 e = false := by
  induction ops generalizing st with
  | nil => exact ⟨h, lookup_false_of_tombstone st e h⟩
  | cons op rest ih =>
    have hstep := step_preserves_tombstone st op e h
    exact ih (step st op).1 hstep

private theorem step_preserves_sorted (st : TwoPhaseState) (op : SetOp)
    (ha : StrictSorted st.addSet) (hr : StrictSorted st.removeSet) :
    StrictSorted (step st op).1.addSet ∧ StrictSorted (step st op).1.removeSet := by
  unfold step
  cases op.op
  · exact ⟨insertSorted_strictSorted op.element st.addSet ha, hr⟩
  · exact ⟨ha, insertSorted_strictSorted op.element st.removeSet hr⟩
  · exact ⟨ha, hr⟩
  · exact ⟨unionSet_strictSorted st.addSet op.peer.addSet,
      unionSet_strictSorted st.removeSet op.peer.removeSet⟩

private theorem runSteps_sorted_and_len (st : TwoPhaseState) (ops : List SetOp)
    (ha : StrictSorted st.addSet) (hr : StrictSorted st.removeSet) :
    StrictSorted (runSteps st ops).1.addSet ∧
      StrictSorted (runSteps st ops).1.removeSet ∧
      (runSteps st ops).2.length = ops.length := by
  induction ops generalizing st with
  | nil => exact ⟨ha, hr, rfl⟩
  | cons op rest ih =>
    have hs := step_preserves_sorted st op ha hr
    have hrest := ih (step st op).1 hs.1 hs.2
    simp only [runSteps]
    exact ⟨hrest.1, hrest.2.1, by simp [hrest.2.2]⟩

private theorem count_partition (recs : List SetStep) :
    countOp SetOpKind.add recs + countOp SetOpKind.remove recs +
      countLookup true recs + countLookup false recs +
      countOp SetOpKind.merge recs = recs.length := by
  induction recs with
  | nil => rfl
  | cons r rs ih =>
    cases hop : r.op <;> cases hp : r.present <;>
      simp [countOp, countLookup, hop, hp] at ih ⊢ <;> omega

theorem evaluate_invariants (input : SpecInput) :
    StrictSorted (evaluate input).finalState.addSet ∧
      StrictSorted (evaluate input).finalState.removeSet ∧
      StrictSorted (evaluate input).elements ∧
      (evaluate input).size = (evaluate input).elements.length ∧
      (∀ e, e ∈ (evaluate input).elements ↔ lookup (evaluate input).finalState e = true) ∧
      (evaluate input).steps.length = input.operations.length ∧
      (evaluate input).addCount + (evaluate input).removeCount +
        (evaluate input).lookupTrueCount + (evaluate input).lookupFalseCount +
        (evaluate input).mergeCount = input.operations.length := by
  have hinitA : StrictSorted (normalizeState input.initial).addSet :=
    normalizeSet_strictSorted input.initial.addSet
  have hinitR : StrictSorted (normalizeState input.initial).removeSet :=
    normalizeSet_strictSorted input.initial.removeSet
  have hrun := runSteps_sorted_and_len (normalizeState input.initial) input.operations hinitA hinitR
  refine ⟨hrun.1, hrun.2.1, ?_, rfl, ?_, hrun.2.2, ?_⟩
  · exact filter_strictSorted _ _ (normalizeSet_strictSorted _)
  · intro e
    simp only [evaluate, visibleElements, List.mem_filter, mem_normalizeSet,
      Bool.not_eq_true', lookup_true_iff]
    constructor
    · rintro ⟨ha, hr⟩
      refine ⟨ha, ?_⟩
      intro hmem
      have : contains (runSteps (normalizeState input.initial) input.operations).1.removeSet e = true :=
        (contains_iff_mem _ _).mpr hmem
      rw [this] at hr
      cases hr
    · rintro ⟨ha, hr⟩
      refine ⟨ha, ?_⟩
      cases h : contains (runSteps (normalizeState input.initial) input.operations).1.removeSet e
      · rfl
      · exact False.elim (hr ((contains_iff_mem _ _).mp h))
  · simp only [evaluate]
    rw [count_partition]
    exact hrun.2.2

end Specs.TwoPhaseSet
