import Lean.Data.Json
import Specs.OracleWire

namespace Specs.OrSet

open Lean (FromJson ToJson)

structure TagPair where
  elem : Nat
  tag : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive OrSetOpKind where
  | add
  | remove
  | merge
  deriving Repr, DecidableEq, FromJson, ToJson

structure OrSetOp where
  kind : OrSetOpKind
  elem : Nat
  peerLive : List TagPair
  peerTombstones : List TagPair
  deriving Repr, DecidableEq, FromJson, ToJson

structure OrSetState where
  live : List TagPair
  tombstones : List TagPair
  deriving Repr, DecidableEq, FromJson, ToJson

inductive StepOutcome where
  | applied
  | rejected
  deriving Repr, DecidableEq, FromJson, ToJson

structure OrSetStep where
  kind : OrSetOpKind
  outcome : StepOutcome
  elem : Nat
  assignedTag : Nat
  removedCount : Nat
  elements : List Nat
  liveCount : Nat
  tombstoneCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  initial : OrSetState
  operations : List OrSetOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalState : OrSetState
  finalElements : List Nat
  steps : List OrSetStep
  appliedCount : Nat
  rejectedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def pairLt (a b : TagPair) : Bool :=
  a.elem < b.elem || (a.elem == b.elem && a.tag < b.tag)

def insertPair (p : TagPair) : List TagPair → List TagPair
  | [] => [p]
  | q :: qs =>
      if p == q then q :: qs
      else if pairLt p q then p :: q :: qs
      else q :: insertPair p qs

def normalizePairs : List TagPair → List TagPair
  | [] => []
  | p :: ps => insertPair p (normalizePairs ps)

def unionPairs (a b : List TagPair) : List TagPair :=
  normalizePairs (a ++ b)

def diffPairs (a tom : List TagPair) : List TagPair :=
  a.filter (fun p => !tom.contains p)

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x == y then y :: ys
      else if x < y then x :: y :: ys
      else y :: insertNat x ys

def elementsOf : List TagPair → List Nat
  | [] => []
  | p :: ps => insertNat p.elem (elementsOf ps)

def maxTagInList : List TagPair → Nat
  | [] => 0
  | p :: ps => Nat.max p.tag (maxTagInList ps)

def maxTag (st : OrSetState) : Nat :=
  Nat.max (maxTagInList st.live) (maxTagInList st.tombstones)

def mergeStates (a b : OrSetState) : OrSetState :=
  let tom := unionPairs a.tombstones b.tombstones
  let liv := diffPairs (unionPairs a.live b.live) tom
  { live := liv, tombstones := tom }

def initState (init : OrSetState) : OrSetState :=
  mergeStates init { live := [], tombstones := [] }

def addElem (st : OrSetState) (elem : Nat) : OrSetState × OrSetStep :=
  let m := maxTag st
  if m < OracleWire.maxSafeInt then
    let freshTag := m + 1
    let nextLive := insertPair { elem := elem, tag := freshTag } st.live
    let nextSt : OrSetState := { live := nextLive, tombstones := st.tombstones }
    ( nextSt
    , { kind := OrSetOpKind.add
        outcome := StepOutcome.applied
        elem := elem
        assignedTag := freshTag
        removedCount := 0
        elements := elementsOf nextLive
        liveCount := nextLive.length
        tombstoneCount := st.tombstones.length } )
  else
    ( st
    , { kind := OrSetOpKind.add
        outcome := StepOutcome.rejected
        elem := elem
        assignedTag := 0
        removedCount := 0
        elements := elementsOf st.live
        liveCount := st.live.length
        tombstoneCount := st.tombstones.length } )

def removeElem (st : OrSetState) (elem : Nat) : OrSetState × OrSetStep :=
  let observed := st.live.filter (fun p => p.elem == elem)
  if observed.isEmpty then
    ( st
    , { kind := OrSetOpKind.remove
        outcome := StepOutcome.rejected
        elem := elem
        assignedTag := 0
        removedCount := 0
        elements := elementsOf st.live
        liveCount := st.live.length
        tombstoneCount := st.tombstones.length } )
  else
    let nextLive := st.live.filter (fun p => p.elem != elem)
    let nextTombs := unionPairs st.tombstones observed
    let nextSt : OrSetState := { live := nextLive, tombstones := nextTombs }
    ( nextSt
    , { kind := OrSetOpKind.remove
        outcome := StepOutcome.applied
        elem := elem
        assignedTag := 0
        removedCount := observed.length
        elements := elementsOf nextLive
        liveCount := nextLive.length
        tombstoneCount := nextTombs.length } )

def step (st : OrSetState) (op : OrSetOp) : OrSetState × OrSetStep :=
  match op.kind with
  | OrSetOpKind.add => addElem st op.elem
  | OrSetOpKind.remove => removeElem st op.elem
  | OrSetOpKind.merge =>
      let nextSt := mergeStates st { live := op.peerLive, tombstones := op.peerTombstones }
      ( nextSt
      , { kind := OrSetOpKind.merge
          outcome := StepOutcome.applied
          elem := op.elem
          assignedTag := 0
          removedCount := 0
          elements := elementsOf nextSt.live
          liveCount := nextSt.live.length
          tombstoneCount := nextSt.tombstones.length } )

def runSteps (st : OrSetState) : List OrSetOp → OrSetState × List OrSetStep
  | [] => (st, [])
  | op :: rest =>
      let (st', rec) := step st op
      let (finalSt, recs) := runSteps st' rest
      (finalSt, rec :: recs)

def countOutcome (target : StepOutcome) (steps : List OrSetStep) : Nat :=
  (steps.filter (fun s => decide (s.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let init := initState input.initial
  let (finalSt, stepList) := runSteps init input.operations
  { finalState := finalSt
    finalElements := elementsOf finalSt.live
    steps := stepList
    appliedCount := countOutcome StepOutcome.applied stepList
    rejectedCount := countOutcome StepOutcome.rejected stepList }

private def checkSafeNatField (ctx : String) (field : String) (j : Lean.Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← Lean.fromJson? (α := Nat) val
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

private def checkTagPairArr (ctx : String) (arrJson : Lean.Json) : Except String Unit := do
  let elems ← OracleWire.getArrElems ctx arrJson
  for (item, idx) in elems.zipIdx do
    let itemCtx := s!"{ctx}[{idx}]"
    OracleWire.checkExactKeys itemCtx ["elem", "tag"] item
    checkSafeNatField itemCtx "elem" item
    checkSafeNatField itemCtx "tag" item

private def checkOrSetState (ctx : String) (stateJson : Lean.Json) : Except String Unit := do
  OracleWire.checkExactKeys ctx ["live", "tombstones"] stateJson
  let liveJson ← OracleWire.getObjField ctx "live" stateJson
  checkTagPairArr s!"{ctx}.live" liveJson
  let tombJson ← OracleWire.getObjField ctx "tombstones" stateJson
  checkTagPairArr s!"{ctx}.tombstones" tombJson

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["initial", "operations"] j
  let initJson ← OracleWire.getObjField "payload" "initial" j
  checkOrSetState "initial" initJson
  let opsJson ← OracleWire.getObjField "payload" "operations" j
  let opElems ← OracleWire.getArrElems "operations" opsJson
  for (item, idx) in opElems.zipIdx do
    let ctx := s!"operations[{idx}]"
    OracleWire.checkExactKeys ctx ["kind", "elem", "peerLive", "peerTombstones"] item
    OracleWire.requireStrField ctx "kind" item
    let kindJson ← OracleWire.getObjField ctx "kind" item
    let _ ← Lean.fromJson? (α := OrSetOpKind) kindJson
    checkSafeNatField ctx "elem" item
    let plJson ← OracleWire.getObjField ctx "peerLive" item
    checkTagPairArr s!"{ctx}.peerLive" plJson
    let ptJson ← OracleWire.getObjField ctx "peerTombstones" item
    checkTagPairArr s!"{ctx}.peerTombstones" ptJson
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { initial := { live := [{ elem := 10, tag := 1 }], tombstones := [] }
        operations :=
          [ { kind := OrSetOpKind.add, elem := 20, peerLive := [], peerTombstones := [] }
          , { kind := OrSetOpKind.remove, elem := 10, peerLive := [], peerTombstones := [] }
          , { kind := OrSetOpKind.remove, elem := 99, peerLive := [], peerTombstones := [] }
          , { kind := OrSetOpKind.merge
              elem := 0
              peerLive := [{ elem := 10, tag := 3 }, { elem := 30, tag := 4 }]
              peerTombstones := [{ elem := 20, tag := 2 }] } ] } =
      { finalState :=
          { live := [{ elem := 10, tag := 3 }, { elem := 30, tag := 4 }]
            tombstones := [{ elem := 10, tag := 1 }, { elem := 20, tag := 2 }] }
        finalElements := [10, 30]
        steps :=
          [ { kind := OrSetOpKind.add, outcome := StepOutcome.applied, elem := 20, assignedTag := 2, removedCount := 0, elements := [10, 20], liveCount := 2, tombstoneCount := 0 }
          , { kind := OrSetOpKind.remove, outcome := StepOutcome.applied, elem := 10, assignedTag := 0, removedCount := 1, elements := [20], liveCount := 1, tombstoneCount := 1 }
          , { kind := OrSetOpKind.remove, outcome := StepOutcome.rejected, elem := 99, assignedTag := 0, removedCount := 0, elements := [20], liveCount := 1, tombstoneCount := 1 }
          , { kind := OrSetOpKind.merge, outcome := StepOutcome.applied, elem := 0, assignedTag := 0, removedCount := 0, elements := [10, 30], liveCount := 2, tombstoneCount := 2 } ]
        appliedCount := 3
        rejectedCount := 1 } := by
  decide

example :
    evaluate
      { initial := { live := [], tombstones := [] }
        operations :=
          [ { kind := OrSetOpKind.add, elem := 5, peerLive := [], peerTombstones := [] }
          , { kind := OrSetOpKind.remove, elem := 5, peerLive := [], peerTombstones := [] }
          , { kind := OrSetOpKind.add, elem := 5, peerLive := [], peerTombstones := [] } ] } =
      { finalState :=
          { live := [{ elem := 5, tag := 2 }]
            tombstones := [{ elem := 5, tag := 1 }] }
        finalElements := [5]
        steps :=
          [ { kind := OrSetOpKind.add, outcome := StepOutcome.applied, elem := 5, assignedTag := 1, removedCount := 0, elements := [5], liveCount := 1, tombstoneCount := 0 }
          , { kind := OrSetOpKind.remove, outcome := StepOutcome.applied, elem := 5, assignedTag := 0, removedCount := 1, elements := [], liveCount := 0, tombstoneCount := 1 }
          , { kind := OrSetOpKind.add, outcome := StepOutcome.applied, elem := 5, assignedTag := 2, removedCount := 0, elements := [5], liveCount := 1, tombstoneCount := 1 } ]
        appliedCount := 3
        rejectedCount := 0 } := by
  decide

example :
    evaluate
      { initial :=
          { live := [{ elem := 7, tag := 9007199254740991 }, { elem := 7, tag := 9007199254740991 }]
            tombstones := [{ elem := 8, tag := 4 }] }
        operations :=
          [ { kind := OrSetOpKind.add, elem := 9, peerLive := [], peerTombstones := [] }
          , { kind := OrSetOpKind.merge, elem := 0, peerLive := [{ elem := 8, tag := 4 }], peerTombstones := [] } ] } =
      { finalState :=
          { live := [{ elem := 7, tag := 9007199254740991 }]
            tombstones := [{ elem := 8, tag := 4 }] }
        finalElements := [7]
        steps :=
          [ { kind := OrSetOpKind.add, outcome := StepOutcome.rejected, elem := 9, assignedTag := 0, removedCount := 0, elements := [7], liveCount := 1, tombstoneCount := 1 }
          , { kind := OrSetOpKind.merge, outcome := StepOutcome.applied, elem := 0, assignedTag := 0, removedCount := 0, elements := [7], liveCount := 1, tombstoneCount := 1 } ]
        appliedCount := 1
        rejectedCount := 1 } := by
  decide

private def SortedPairs (xs : List TagPair) : Prop :=
  List.Pairwise (fun a b => pairLt a b = true) xs

private def ValidState (st : OrSetState) : Prop :=
  SortedPairs st.live ∧ SortedPairs st.tombstones ∧ ∀ p ∈ st.live, p ∉ st.tombstones

private theorem pairLt_irrefl (a : TagPair) : pairLt a a = false := by
  simp [pairLt]

private theorem pairLt_asym {a b : TagPair} (h1 : pairLt a b = true) (h2 : pairLt b a = true) : False := by
  simp only [pairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
  omega

private theorem pairLt_trans {a b c : TagPair}
    (h1 : pairLt a b = true) (h2 : pairLt b c = true) : pairLt a c = true := by
  simp only [pairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  omega

private theorem pairLt_trichotomy (a b : TagPair) :
    a = b ∨ pairLt a b = true ∨ pairLt b a = true := by
  by_cases he : a.elem = b.elem
  · by_cases ht : a.tag = b.tag
    · left
      cases a; cases b
      simp_all
    · right
      simp only [pairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega
  · right
    simp only [pairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega

private theorem mem_insertPair {p x : TagPair} {xs : List TagPair} :
    x ∈ insertPair p xs ↔ x = p ∨ x ∈ xs := by
  induction xs with
  | nil =>
    simp [insertPair]
  | cons q qs ih =>
    simp only [insertPair]
    split
    · next h =>
      have hpq : p = q := beq_iff_eq.mp h
      subst hpq
      simp only [List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · exact hx
    · split
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | hxp | hxqs)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hxp
          · exact Or.inr (Or.inr hxqs)
        · rintro (hxp | rfl | hxqs)
          · exact Or.inr (Or.inl hxp)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hxqs)

private theorem mem_normalizePairs {x : TagPair} {xs : List TagPair} :
    x ∈ normalizePairs xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [normalizePairs]
  | cons p ps ih =>
    simp only [normalizePairs, mem_insertPair, List.mem_cons, ih]

private theorem mem_unionPairs {x : TagPair} {a b : List TagPair} :
    x ∈ unionPairs a b ↔ x ∈ a ∨ x ∈ b := by
  simp [unionPairs, mem_normalizePairs, List.mem_append]

private theorem mem_diffPairs {x : TagPair} {a tom : List TagPair} :
    x ∈ diffPairs a tom ↔ x ∈ a ∧ x ∉ tom := by
  simp [diffPairs, List.mem_filter]

private theorem sortedPairs_insertPair {p : TagPair} {xs : List TagPair}
    (hxs : SortedPairs xs) : SortedPairs (insertPair p xs) := by
  induction xs with
  | nil =>
    simp [SortedPairs, insertPair]
  | cons q qs ih =>
    simp only [insertPair]
    split
    · exact hxs
    · next hne =>
      split
      · next hpq =>
        have hq : ∀ y ∈ qs, pairLt q y = true := (List.pairwise_cons.mp hxs).1
        refine List.pairwise_cons.mpr ⟨?_, hxs⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hyqs
        · exact hpq
        · exact pairLt_trans hpq (hq y hyqs)
      · next hnotlt =>
        have hpq_neq : p ≠ q := fun h => hne (beq_iff_eq.mpr h)
        have hqp : pairLt q p = true := by
          rcases pairLt_trichotomy p q with rfl | h1 | h2
          · exact absurd rfl hpq_neq
          · exact absurd h1 hnotlt
          · exact h2
        have hcons := List.pairwise_cons.mp hxs
        refine List.pairwise_cons.mpr ⟨?_, ih hcons.2⟩
        intro y hy
        rw [mem_insertPair] at hy
        rcases hy with rfl | hyqs
        · exact hqp
        · exact hcons.1 y hyqs

private theorem sortedPairs_normalizePairs (xs : List TagPair) :
    SortedPairs (normalizePairs xs) := by
  induction xs with
  | nil => simp [SortedPairs, normalizePairs]
  | cons p ps ih => exact sortedPairs_insertPair ih

private theorem sortedPairs_filter {xs : List TagPair} (p : TagPair → Bool)
    (h : SortedPairs xs) : SortedPairs (xs.filter p) :=
  List.Pairwise.filter p h

private theorem sortedPairs_ext {xs ys : List TagPair}
    (hxs : SortedPairs xs) (hys : SortedPairs ys)
    (hmem : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      have : y ∈ ([] : List TagPair) := (hmem y).mpr (List.mem_cons_self ..)
      simp at this
  | cons x xs' ih =>
    cases ys with
    | nil =>
      have : x ∈ ([] : List TagPair) := (hmem x).mp (List.mem_cons_self ..)
      simp at this
    | cons y ys' =>
      have hcx := List.pairwise_cons.mp hxs
      have hcy := List.pairwise_cons.mp hys
      have hx_in_y : x ∈ y :: ys' := (hmem x).mp (List.mem_cons_self ..)
      have hy_in_x : y ∈ x :: xs' := (hmem y).mpr (List.mem_cons_self ..)
      have hxy : x = y := by
        simp only [List.mem_cons] at hx_in_y hy_in_x
        rcases hx_in_y with rfl | hx_ys'
        · rfl
        · rcases hy_in_x with rfl | hy_xs'
          · rfl
          · exact absurd (hcx.1 y hy_xs') (fun h1 => pairLt_asym h1 (hcy.1 x hx_ys'))
      subst hxy
      congr 1
      apply ih hcx.2 hcy.2
      intro z
      constructor
      · intro hz
        have hz_ne : z ≠ x := by
          intro heq; subst heq
          exact Bool.noConfusion (Eq.trans (pairLt_irrefl z).symm (hcx.1 z hz))
        have hzy : z ∈ x :: ys' := (hmem z).mp (List.mem_cons_of_mem x hz)
        simp only [List.mem_cons] at hzy
        rcases hzy with rfl | hzy'
        · exact absurd rfl hz_ne
        · exact hzy'
      · intro hz
        have hz_ne : z ≠ x := by
          intro heq; subst heq
          exact Bool.noConfusion (Eq.trans (pairLt_irrefl z).symm (hcy.1 z hz))
        have hzx : z ∈ x :: xs' := (hmem z).mpr (List.mem_cons_of_mem x hz)
        simp only [List.mem_cons] at hzx
        rcases hzx with rfl | hzx'
        · exact absurd rfl hz_ne
        · exact hzx'

private theorem validState_mergeStates (a b : OrSetState) : ValidState (mergeStates a b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact sortedPairs_filter _ (sortedPairs_normalizePairs _)
  · exact sortedPairs_normalizePairs _
  · intro p hp
    exact ((mem_diffPairs).mp hp).2

private theorem le_maxTagInList (p : TagPair) (ps : List TagPair) (hp : p ∈ ps) :
    p.tag ≤ maxTagInList ps := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [List.mem_cons] at hp
    simp only [maxTagInList]
    rcases hp with rfl | hqs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hqs) (Nat.le_max_right _ _)

private theorem le_maxTag_live (p : TagPair) (st : OrSetState) (hp : p ∈ st.live) :
    p.tag ≤ maxTag st :=
  Nat.le_trans (le_maxTagInList p st.live hp) (Nat.le_max_left _ _)

private theorem le_maxTag_tombstones (p : TagPair) (st : OrSetState) (hp : p ∈ st.tombstones) :
    p.tag ≤ maxTag st :=
  Nat.le_trans (le_maxTagInList p st.tombstones hp) (Nat.le_max_right _ _)

private theorem mem_insertNat {x z : Nat} {xs : List Nat} :
    z ∈ insertNat x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons y ys ih =>
    simp only [insertNat]
    split
    · next h =>
      have hxy : x = y := beq_iff_eq.mp h
      subst hxy
      simp only [List.mem_cons]
      constructor
      · intro hz; exact Or.inr hz
      · rintro (rfl | hz)
        · exact Or.inl rfl
        · exact hz
    · split
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | hzx | hzys)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hzx
          · exact Or.inr (Or.inr hzys)
        · rintro (hzx | rfl | hzys)
          · exact Or.inr (Or.inl hzx)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hzys)

private theorem mem_elementsOf {x : Nat} {ps : List TagPair} :
    x ∈ elementsOf ps ↔ ∃ p ∈ ps, p.elem = x := by
  induction ps with
  | nil => simp [elementsOf]
  | cons q qs ih =>
    simp only [elementsOf, mem_insertNat, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · exact ⟨q, Or.inl rfl, rfl⟩
      · exact ⟨p, Or.inr hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rcases hp with rfl | hp'
      · exact Or.inl rfl
      · exact Or.inr ⟨p, hp', rfl⟩

private theorem countOutcome_sum (steps : List OrSetStep) :
    countOutcome StepOutcome.applied steps + countOutcome StepOutcome.rejected steps = steps.length := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    cases h : s.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

theorem initState_preserves_invariants (init : OrSetState) :
    let st := initState init
    (∀ p ∈ st.live, p ∉ st.tombstones) ∧
      (∀ p ∈ st.live, p ∈ init.live ∧ p ∉ init.tombstones) ∧
      (∀ p ∈ st.tombstones, p ∈ init.tombstones) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact ((mem_diffPairs).mp hp).2
  · intro p hp
    simp only [initState, mergeStates, mem_diffPairs, mem_unionPairs] at hp
    rcases hp with ⟨hl | hnil, hnot⟩
    · exact ⟨hl, fun htom => hnot (Or.inl htom)⟩
    · simp at hnil
  · intro p hp
    simp only [initState, mergeStates, mem_unionPairs] at hp
    rcases hp with h1 | h2
    · exact h1
    · simp at h2

theorem mergeStates_idempotent (st : OrSetState)
    (hdisj : ∀ p ∈ st.live, p ∉ st.tombstones) :
    mergeStates st st = st ↔ SortedPairs st.live ∧ SortedPairs st.tombstones := by
  have hm := validState_mergeStates st st
  constructor
  · intro heq
    rw [← heq]
    exact ⟨hm.1, hm.2.1⟩
  · rintro ⟨hl, ht⟩
    cases st with
    | mk liv tom =>
      dsimp only at hdisj hl ht
      have hlive_eq : (mergeStates { live := liv, tombstones := tom } { live := liv, tombstones := tom }).live = liv := by
        apply sortedPairs_ext hm.1 hl
        intro p
        simp only [mergeStates, mem_diffPairs, mem_unionPairs]
        constructor
        · rintro ⟨hp | hp, _⟩ <;> exact hp
        · intro hp
          refine ⟨Or.inl hp, ?_⟩
          rintro (h1 | h2)
          · exact hdisj p hp h1
          · exact hdisj p hp h2
      have htom_eq : (mergeStates { live := liv, tombstones := tom } { live := liv, tombstones := tom }).tombstones = tom := by
        apply sortedPairs_ext hm.2.1 ht
        intro p
        simp only [mergeStates, mem_unionPairs]
        constructor
        · rintro (h | h) <;> exact h
        · intro h; exact Or.inl h
      simp only [mergeStates] at hlive_eq htom_eq ⊢
      rw [hlive_eq, htom_eq]

theorem mergeStates_commutative (a b : OrSetState) :
    mergeStates a b = mergeStates b a := by
  have ha := validState_mergeStates a b
  have hb := validState_mergeStates b a
  have htom : unionPairs a.tombstones b.tombstones = unionPairs b.tombstones a.tombstones := by
    apply sortedPairs_ext ha.2.1 hb.2.1
    intro p
    simp only [mergeStates, mem_unionPairs]
    exact or_comm
  have hlive : (mergeStates a b).live = (mergeStates b a).live := by
    apply sortedPairs_ext ha.1 hb.1
    intro p
    simp only [mergeStates, mem_diffPairs, mem_unionPairs]
    constructor
    · rintro ⟨h1 | h2, hnot⟩
      · exact ⟨Or.inr h1, fun h => hnot (or_comm.mp h)⟩
      · exact ⟨Or.inl h2, fun h => hnot (or_comm.mp h)⟩
    · rintro ⟨h1 | h2, hnot⟩
      · exact ⟨Or.inr h1, fun h => hnot (or_comm.mp h)⟩
      · exact ⟨Or.inl h2, fun h => hnot (or_comm.mp h)⟩
  simp only [mergeStates] at hlive ⊢
  rw [hlive, htom]

theorem mergeStates_associative (a b c : OrSetState) :
    mergeStates (mergeStates a b) c = mergeStates a (mergeStates b c) := by
  have hl := validState_mergeStates (mergeStates a b) c
  have hr := validState_mergeStates a (mergeStates b c)
  have htom : (mergeStates (mergeStates a b) c).tombstones = (mergeStates a (mergeStates b c)).tombstones := by
    apply sortedPairs_ext hl.2.1 hr.2.1
    intro p
    simp only [mergeStates, mem_unionPairs]
    exact or_assoc
  have hlive : (mergeStates (mergeStates a b) c).live = (mergeStates a (mergeStates b c)).live := by
    apply sortedPairs_ext hl.1 hr.1
    intro p
    simp only [mergeStates, mem_diffPairs, mem_unionPairs]
    constructor
    · rintro ⟨⟨ha | hb, _⟩ | hc, hnt⟩
      · exact ⟨Or.inl ha, fun h => hnt (or_assoc.mpr h)⟩
      · exact ⟨Or.inr ⟨Or.inl hb, fun hbc => hnt (or_assoc.mpr (Or.inr hbc))⟩, fun h => hnt (or_assoc.mpr h)⟩
      · exact ⟨Or.inr ⟨Or.inr hc, fun hbc => hnt (or_assoc.mpr (Or.inr hbc))⟩, fun h => hnt (or_assoc.mpr h)⟩
    · rintro ⟨ha | ⟨hb | hc, _⟩, hnt⟩
      · exact ⟨Or.inl ⟨Or.inl ha, fun hab => hnt (or_assoc.mp (Or.inl hab))⟩, fun h => hnt (or_assoc.mp h)⟩
      · exact ⟨Or.inl ⟨Or.inr hb, fun hab => hnt (or_assoc.mp (Or.inl hab))⟩, fun h => hnt (or_assoc.mp h)⟩
      · exact ⟨Or.inr hc, fun h => hnt (or_assoc.mp h)⟩
  simp only [mergeStates] at hlive htom ⊢
  rw [hlive, htom]

theorem addElem_attaches_fresh_tag (st : OrSetState) (elem : Nat)
    (hlt : maxTag st < OracleWire.maxSafeInt) :
    let (st', dec) := addElem st elem
    let t := maxTag st + 1
    dec.outcome = StepOutcome.applied ∧
      dec.assignedTag = t ∧
      1 ≤ t ∧ t ≤ OracleWire.maxSafeInt ∧
      { elem := elem, tag := t } ∉ st.live ∧
      { elem := elem, tag := t } ∉ st.tombstones ∧
      { elem := elem, tag := t } ∈ st'.live ∧
      elem ∈ dec.elements := by
  simp only [addElem, hlt, ↓reduceIte]
  refine ⟨trivial, trivial, Nat.succ_pos _, hlt, ?_, ?_, ?_, ?_⟩
  · intro hmem
    have hle := le_maxTag_live { elem := elem, tag := maxTag st + 1 } st hmem
    dsimp only at hle
    omega
  · intro hmem
    have hle := le_maxTag_tombstones { elem := elem, tag := maxTag st + 1 } st hmem
    dsimp only at hle
    omega
  · exact mem_insertPair.mpr (Or.inl rfl)
  · exact mem_elementsOf.mpr ⟨{ elem := elem, tag := maxTag st + 1 }, mem_insertPair.mpr (Or.inl rfl), rfl⟩

theorem removeElem_only_observed (st : OrSetState) (elem : Nat) :
    let (st', dec) := removeElem st elem
    (∀ p ∈ st'.live, p.elem ≠ elem) ∧
      (∀ p ∈ st'.tombstones, p ∈ st.tombstones ∨ (p ∈ st.live ∧ p.elem = elem)) ∧
      (dec.outcome = StepOutcome.applied → dec.removedCount > 0) := by
  dsimp only [removeElem]
  split
  · next hempty =>
    have hnone : ∀ p ∈ st.live, p.elem ≠ elem := by
      intro p hp hpe
      have hmem : p ∈ st.live.filter (fun q => q.elem == elem) :=
        List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr hpe⟩
      cases hflt : st.live.filter (fun q => q.elem == elem) with
      | nil => simp [hflt] at hmem
      | cons _ _ => simp [hflt] at hempty
    refine ⟨hnone, fun _ hp => Or.inl hp, fun h => by cases h⟩
  · next hnonempty =>
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have h := List.mem_filter.mp hp
      simpa using h.2
    · intro p hp
      rcases (mem_unionPairs).mp hp with ht | ho
      · exact Or.inl ht
      · have h := List.mem_filter.mp ho
        exact Or.inr ⟨h.1, beq_iff_eq.mp h.2⟩
    · intro _
      cases hflt : st.live.filter (fun p => p.elem == elem) with
      | nil => simp [hflt] at hnonempty
      | cons _ _ => simp

theorem concurrent_add_remove_retains (st : OrSetState) (elem : Nat)
    (hlt : maxTag st < OracleWire.maxSafeInt) :
    let stAdd := (addElem st elem).1
    let stRem := (removeElem st elem).1
    elem ∈ elementsOf (mergeStates stAdd stRem).live ∧
      elem ∈ elementsOf (mergeStates stRem stAdd).live := by
  dsimp only
  have hadd := addElem_attaches_fresh_tag st elem hlt
  have hrem := removeElem_only_observed st elem
  dsimp only at hadd hrem
  let p : TagPair := { elem := elem, tag := maxTag st + 1 }
  have hp_not_tom_rem : p ∉ (removeElem st elem).1.tombstones := by
    intro hmem
    rcases hrem.2.1 p hmem with h1 | ⟨h2, _⟩
    · exact hadd.2.2.2.2.2.1 h1
    · exact hadd.2.2.2.2.1 h2
  have hp_not_tom_add : p ∉ (addElem st elem).1.tombstones := by
    simp only [addElem, hlt, ↓reduceIte]
    exact hadd.2.2.2.2.2.1
  have hp_in_left : p ∈ (mergeStates (addElem st elem).1 (removeElem st elem).1).live := by
    simp only [mergeStates, mem_diffPairs, mem_unionPairs]
    refine ⟨Or.inl hadd.2.2.2.2.2.2.1, ?_⟩
    intro htom
    rcases htom with h1 | h2
    · exact hp_not_tom_add h1
    · exact hp_not_tom_rem h2
  have hcomm : mergeStates (addElem st elem).1 (removeElem st elem).1 =
      mergeStates (removeElem st elem).1 (addElem st elem).1 :=
    mergeStates_commutative _ _
  refine ⟨mem_elementsOf.mpr ⟨p, hp_in_left, rfl⟩, ?_⟩
  rw [← hcomm]
  exact mem_elementsOf.mpr ⟨p, hp_in_left, rfl⟩

theorem evaluate_accounting (input : SpecInput) :
    let out := evaluate input
    out.steps.length = input.operations.length ∧
      out.appliedCount + out.rejectedCount = input.operations.length ∧
      out.finalElements = elementsOf out.finalState.live ∧
      (∀ p ∈ out.finalState.live, p ∉ out.finalState.tombstones) := by
  have hlen : ∀ st ops, (runSteps st ops).2.length = ops.length := by
    intro st ops
    induction ops generalizing st with
    | nil => rfl
    | cons op rest ih => simp [runSteps, ih]
  have hdisj_step : ∀ st op, (∀ p ∈ st.live, p ∉ st.tombstones) →
      ∀ p ∈ (step st op).1.live, p ∉ (step st op).1.tombstones := by
    intro st op hdisj p hp
    cases hkind : op.kind
    · simp only [step, hkind, addElem] at hp ⊢
      by_cases hlt : maxTag st < OracleWire.maxSafeInt
      · simp only [hlt, ↓reduceIte] at hp ⊢
        rw [mem_insertPair] at hp
        rcases hp with rfl | hlive
        · intro htom
          have hle := le_maxTag_tombstones _ st htom
          dsimp only at hle
          omega
        · exact hdisj p hlive
      · simp only [hlt, ↓reduceIte] at hp ⊢
        exact hdisj p hp
    · simp only [step, hkind, removeElem] at hp ⊢
      by_cases hempty : (st.live.filter (fun p => p.elem == op.elem)).isEmpty = true
      · simp only [hempty] at hp ⊢
        exact hdisj p hp
      · simp only [hempty] at hp ⊢
        have hfl := List.mem_filter.mp hp
        intro htom
        rcases (mem_unionPairs).mp htom with hst | hobs
        · exact hdisj p hfl.1 hst
        · have hobs_mem := List.mem_filter.mp hobs
          simp only [bne_iff_ne, ne_eq, beq_iff_eq] at hfl hobs_mem
          exact hfl.2 hobs_mem.2
    · simp only [step, hkind] at hp ⊢
      exact ((mem_diffPairs).mp hp).2
  have hdisj_run : ∀ st ops, (∀ p ∈ st.live, p ∉ st.tombstones) →
      ∀ p ∈ (runSteps st ops).1.live, p ∉ (runSteps st ops).1.tombstones := by
    intro st ops
    induction ops generalizing st with
    | nil =>
      intro h p hp
      exact h p hp
    | cons op rest ih =>
      intro h p hp
      simp only [runSteps] at hp
      exact ih (step st op).1 (hdisj_step st op h) p hp
  dsimp only [evaluate]
  refine ⟨hlen (initState input.initial) input.operations, ?_, rfl, ?_⟩
  · rw [countOutcome_sum, hlen]
  · exact hdisj_run (initState input.initial) input.operations
      (initState_preserves_invariants input.initial).1

end Specs.OrSet
