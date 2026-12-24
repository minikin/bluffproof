import Lean.Data.Json
import Specs.OracleWire

namespace Specs.MvRegister

open Lean (FromJson ToJson)

def maxReplicas : Nat := 32

structure Sibling where
  value : Nat
  versionClock : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive RegisterOpKind where
  | write
  | merge
  deriving Repr, DecidableEq, FromJson, ToJson

structure RegisterOp where
  kind : RegisterOpKind
  replica : Nat
  value : Nat
  peer : List Sibling
  deriving Repr, DecidableEq, FromJson, ToJson

inductive StepOutcome where
  | applied
  | rejected
  deriving Repr, DecidableEq, FromJson, ToJson

structure RegisterStep where
  kind : RegisterOpKind
  outcome : StepOutcome
  siblings : List Sibling
  values : List Nat
  siblingCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  nodeCount : Nat
  initial : List Sibling
  operations : List RegisterOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  effectiveNodeCount : Nat
  finalSiblings : List Sibling
  finalValues : List Nat
  steps : List RegisterStep
  appliedCount : Nat
  rejectedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def normalizeClock : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, [] => 0 :: normalizeClock n []
  | n + 1, x :: xs => x :: normalizeClock n xs

def normalizeSibling (n : Nat) (s : Sibling) : Sibling :=
  { value := s.value, versionClock := normalizeClock n s.versionClock }

def clockLe : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x ≤ y) && clockLe xs ys
  | _, _ => false

def clockLt (a b : List Nat) : Bool :=
  clockLe a b && !clockLe b a

def clockLexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x < y || (x == y && clockLexLt xs ys)

def siblingLt (a b : Sibling) : Bool :=
  a.value < b.value || (a.value == b.value && clockLexLt a.versionClock b.versionClock)

def insertSibling (s : Sibling) : List Sibling → List Sibling
  | [] => [s]
  | t :: ts =>
      if s == t then t :: ts
      else if siblingLt s t then s :: t :: ts
      else t :: insertSibling s ts

def sortDedupSiblings : List Sibling → List Sibling
  | [] => []
  | s :: ss => insertSibling s (sortDedupSiblings ss)

def pruneSiblings (n : Nat) (xs : List Sibling) : List Sibling :=
  let norm := xs.map (normalizeSibling n)
  let survivors := norm.filter (fun a => !norm.any (fun b => clockLt a.versionClock b.versionClock))
  sortDedupSiblings survivors

def mergeSiblings (n : Nat) (a b : List Sibling) : List Sibling :=
  pruneSiblings n (a ++ b)

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x == y then y :: ys
      else if x < y then x :: y :: ys
      else y :: insertNat x ys

def valuesOf : List Sibling → List Nat
  | [] => []
  | s :: ss => insertNat s.value (valuesOf ss)

def maxClockPairwise : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => Nat.max a b :: maxClockPairwise as bs

def mergeAllClocks (n : Nat) (xs : List Sibling) : List Nat :=
  xs.foldl (fun acc s => maxClockPairwise acc (normalizeClock n s.versionClock)) (normalizeClock n [])

def getAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAt xs k

def incAt : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, 0 => (x + 1) :: xs
  | x :: xs, k + 1 => x :: incAt xs k

def step (effNodes : Nat) (siblings : List Sibling) (op : RegisterOp) :
    List Sibling × RegisterStep :=
  match op.kind with
  | RegisterOpKind.write =>
      if op.replica < effNodes then
        let baseClock := mergeAllClocks effNodes siblings
        if getAt baseClock op.replica < OracleWire.maxSafeInt then
          let nextClock := incAt baseClock op.replica
          let nextSiblings : List Sibling := [{ value := op.value, versionClock := nextClock }]
          ( nextSiblings
          , { kind := RegisterOpKind.write
              outcome := StepOutcome.applied
              siblings := nextSiblings
              values := [op.value]
              siblingCount := 1 } )
        else
          ( siblings
          , { kind := RegisterOpKind.write
              outcome := StepOutcome.rejected
              siblings := siblings
              values := valuesOf siblings
              siblingCount := siblings.length } )
      else
        ( siblings
        , { kind := RegisterOpKind.write
            outcome := StepOutcome.rejected
            siblings := siblings
            values := valuesOf siblings
            siblingCount := siblings.length } )
  | RegisterOpKind.merge =>
      let nextSiblings := mergeSiblings effNodes siblings op.peer
      ( nextSiblings
      , { kind := RegisterOpKind.merge
          outcome := StepOutcome.applied
          siblings := nextSiblings
          values := valuesOf nextSiblings
          siblingCount := nextSiblings.length } )

def runSteps (effNodes : Nat) (siblings : List Sibling) :
    List RegisterOp → List Sibling × List RegisterStep
  | [] => (siblings, [])
  | op :: rest =>
      let (st', rec) := step effNodes siblings op
      let (finalSt, recs) := runSteps effNodes st' rest
      (finalSt, rec :: recs)

def countOutcome (target : StepOutcome) (steps : List RegisterStep) : Nat :=
  (steps.filter (fun s => decide (s.outcome = target))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let effNodes := Nat.min maxReplicas input.nodeCount
  let initSiblings := pruneSiblings effNodes input.initial
  let (finalSt, stepList) := runSteps effNodes initSiblings input.operations
  { effectiveNodeCount := effNodes
    finalSiblings := finalSt
    finalValues := valuesOf finalSt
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

private def checkSiblingArr (ctx : String) (arrJson : Lean.Json) : Except String Unit := do
  let elems ← OracleWire.getArrElems ctx arrJson
  for (item, idx) in elems.zipIdx do
    let itemCtx := s!"{ctx}[{idx}]"
    OracleWire.checkExactKeys itemCtx ["value", "versionClock"] item
    checkSafeNatField itemCtx "value" item
    let vcJson ← OracleWire.getObjField itemCtx "versionClock" item
    checkSafeNatArr s!"{itemCtx}.versionClock" vcJson

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["nodeCount", "initial", "operations"] j
  checkSafeNatField "payload" "nodeCount" j
  let initJson ← OracleWire.getObjField "payload" "initial" j
  checkSiblingArr "initial" initJson
  let opsJson ← OracleWire.getObjField "payload" "operations" j
  let opElems ← OracleWire.getArrElems "operations" opsJson
  for (item, idx) in opElems.zipIdx do
    let ctx := s!"operations[{idx}]"
    OracleWire.checkExactKeys ctx ["kind", "replica", "value", "peer"] item
    OracleWire.requireStrField ctx "kind" item
    let kindJson ← OracleWire.getObjField ctx "kind" item
    let _ ← Lean.fromJson? (α := RegisterOpKind) kindJson
    checkSafeNatField ctx "replica" item
    checkSafeNatField ctx "value" item
    let peerJson ← OracleWire.getObjField ctx "peer" item
    checkSiblingArr s!"{ctx}.peer" peerJson
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { nodeCount := 2
        initial := []
        operations :=
          [ { kind := RegisterOpKind.write, replica := 0, value := 10, peer := [] }
          , { kind := RegisterOpKind.merge, replica := 0, value := 0, peer := [{ value := 20, versionClock := [0, 1] }] }
          , { kind := RegisterOpKind.merge, replica := 0, value := 0, peer := [{ value := 5, versionClock := [1, 0] }, { value := 30, versionClock := [1, 1] }] }
          , { kind := RegisterOpKind.write, replica := 1, value := 40, peer := [] }
          , { kind := RegisterOpKind.write, replica := 2, value := 99, peer := [] } ] } =
      { effectiveNodeCount := 2
        finalSiblings := [{ value := 40, versionClock := [1, 2] }]
        finalValues := [40]
        steps :=
          [ { kind := RegisterOpKind.write, outcome := StepOutcome.applied, siblings := [{ value := 10, versionClock := [1, 0] }], values := [10], siblingCount := 1 }
          , { kind := RegisterOpKind.merge, outcome := StepOutcome.applied, siblings := [{ value := 10, versionClock := [1, 0] }, { value := 20, versionClock := [0, 1] }], values := [10, 20], siblingCount := 2 }
          , { kind := RegisterOpKind.merge, outcome := StepOutcome.applied, siblings := [{ value := 30, versionClock := [1, 1] }], values := [30], siblingCount := 1 }
          , { kind := RegisterOpKind.write, outcome := StepOutcome.applied, siblings := [{ value := 40, versionClock := [1, 2] }], values := [40], siblingCount := 1 }
          , { kind := RegisterOpKind.write, outcome := StepOutcome.rejected, siblings := [{ value := 40, versionClock := [1, 2] }], values := [40], siblingCount := 1 } ]
        appliedCount := 4
        rejectedCount := 1 } := by
  decide

example :
    evaluate
      { nodeCount := 2
        initial :=
          [ { value := 25, versionClock := [1, 2, 99] }
          , { value := 15, versionClock := [1] }
          , { value := 15, versionClock := [1, 2] } ]
        operations := [] } =
      { effectiveNodeCount := 2
        finalSiblings :=
          [ { value := 15, versionClock := [1, 2] }
          , { value := 25, versionClock := [1, 2] } ]
        finalValues := [15, 25]
        steps := []
        appliedCount := 0
        rejectedCount := 0 } := by
  decide

example :
    evaluate
      { nodeCount := 1
        initial := [{ value := 7, versionClock := [9007199254740991] }]
        operations := [{ kind := RegisterOpKind.write, replica := 0, value := 8, peer := [] }] } =
      { effectiveNodeCount := 1
        finalSiblings := [{ value := 7, versionClock := [9007199254740991] }]
        finalValues := [7]
        steps :=
          [ { kind := RegisterOpKind.write
              outcome := StepOutcome.rejected
              siblings := [{ value := 7, versionClock := [9007199254740991] }]
              values := [7]
              siblingCount := 1 } ]
        appliedCount := 0
        rejectedCount := 1 } := by
  simp [evaluate, maxReplicas, pruneSiblings, normalizeSibling, normalizeClock,
    clockLt, clockLe, sortDedupSiblings, insertSibling, runSteps, step, mergeAllClocks,
    maxClockPairwise, getAt, valuesOf, insertNat, countOutcome, OracleWire.maxSafeInt]

private def SortedSiblings (xs : List Sibling) : Prop :=
  List.Pairwise (fun a b => siblingLt a b = true) xs

private def sumClock : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumClock xs

private theorem normalizeClock_length (n : Nat) (c : List Nat) :
    (normalizeClock n c).length = n := by
  induction n generalizing c with
  | zero => rfl
  | succ k ih =>
    cases c with
    | nil => simp [normalizeClock, ih]
    | cons _ _ => simp [normalizeClock, ih]

private theorem normalizeClock_idempotent (n : Nat) (c : List Nat) :
    normalizeClock n (normalizeClock n c) = normalizeClock n c := by
  induction n generalizing c with
  | zero => rfl
  | succ k ih =>
    cases c with
    | nil => simp [normalizeClock, ih]
    | cons _ _ => simp [normalizeClock, ih]

private theorem normalizeSibling_idempotent (n : Nat) (s : Sibling) :
    normalizeSibling n (normalizeSibling n s) = normalizeSibling n s := by
  simp [normalizeSibling, normalizeClock_idempotent]

private theorem clockLe_refl (a : List Nat) : clockLe a a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [clockLe, ih]

private theorem clockLe_trans {a b c : List Nat}
    (hab : clockLe a b = true) (hbc : clockLe b c = true) : clockLe a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b <;> cases c <;> simp_all [clockLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [clockLe] at hab
    | cons y ys =>
      cases c with
      | nil => simp [clockLe] at hbc
      | cons z zs =>
        simp only [clockLe, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
        exact ⟨Nat.le_trans hab.1 hbc.1, ih hab.2 hbc.2⟩

private theorem clockLe_sum_le {a b : List Nat} (h : clockLe a b = true) :
    sumClock a ≤ sumClock b := by
  induction a generalizing b with
  | nil => simp [sumClock]
  | cons x xs ih =>
    cases b with
    | nil => simp [clockLe] at h
    | cons y ys =>
      simp only [clockLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [sumClock]
      exact Nat.add_le_add h.1 (ih h.2)

private theorem clockLt_sum_lt {a b : List Nat} (h : clockLt a b = true) :
    sumClock a < sumClock b := by
  simp only [clockLt, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨hle, hnle⟩
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [clockLe] at hnle
    | cons _ _ => simp [clockLe] at hle
  | cons x xs ih =>
    cases b with
    | nil => simp [clockLe] at hle
    | cons y ys =>
      simp only [clockLe, Bool.and_eq_true, decide_eq_true_eq] at hle
      simp only [sumClock]
      by_cases hxy : x < y
      · have hs := clockLe_sum_le hle.2
        omega
      · have heq : x = y := by omega
        subst heq
        have hn : clockLe ys xs = false := by
          simp only [clockLe] at hnle
          cases hys : clockLe ys xs with
          | false => rfl
          | true =>
            rw [hys] at hnle
            simp at hnle
        have hlt_tail := ih hle.2 hn
        omega

private theorem clockLt_irrefl_thm (a : List Nat) : clockLt a a = false := by
  simp [clockLt, clockLe_refl]

private theorem clockLt_trans_thm {a b c : List Nat}
    (hab : clockLt a b = true) (hbc : clockLt b c = true) : clockLt a c = true := by
  simp only [clockLt, Bool.and_eq_true, Bool.not_eq_true'] at hab hbc ⊢
  refine ⟨clockLe_trans hab.1 hbc.1, ?_⟩
  cases hca : clockLe c a with
  | false => rfl
  | true =>
    have hba := clockLe_trans hbc.1 hca
    rw [hab.2] at hba
    cases hba

private theorem clockLexLt_irrefl (a : List Nat) : clockLexLt a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [clockLexLt, ih]

private theorem clockLexLt_asym {a b : List Nat}
    (h1 : clockLexLt a b = true) (h2 : clockLexLt b a = true) : False := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp [clockLexLt] at h1 h2
  | cons x xs ih =>
    cases b with
    | nil => simp [clockLexLt] at h1
    | cons y ys =>
      simp only [clockLexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
      rcases h1 with hxy | ⟨rfl, hxs⟩
      · rcases h2 with hyx | ⟨rfl, _⟩ <;> omega
      · rcases h2 with hyx | ⟨_, hys⟩
        · omega
        · exact ih hxs hys

private theorem clockLexLt_trans {a b c : List Nat}
    (h1 : clockLexLt a b = true) (h2 : clockLexLt b c = true) : clockLexLt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b <;> cases c <;> simp_all [clockLexLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [clockLexLt] at h1
    | cons y ys =>
      cases c with
      | nil => simp [clockLexLt] at h2
      | cons z zs =>
        simp only [clockLexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
        rcases h1 with hxy | ⟨rfl, hxs⟩
        · rcases h2 with hyz | ⟨rfl, _⟩
          · exact Or.inl (Nat.lt_trans hxy hyz)
          · exact Or.inl hxy
        · rcases h2 with hyz | ⟨rfl, hys⟩
          · exact Or.inl hyz
          · exact Or.inr ⟨rfl, ih hxs hys⟩

private theorem clockLexLt_trichotomy (a b : List Nat) :
    a = b ∨ clockLexLt a b = true ∨ clockLexLt b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inl rfl
    | cons _ _ => exact Or.inr (Or.inl rfl)
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr rfl)
    | cons y ys =>
      by_cases hxy : x < y
      · exact Or.inr (Or.inl (by simp [clockLexLt, hxy]))
      · by_cases hyx : y < x
        · exact Or.inr (Or.inr (by simp [clockLexLt, hyx]))
        · have heq : x = y := by omega
          subst heq
          rcases ih ys with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by simp [clockLexLt, h1]))
          · exact Or.inr (Or.inr (by simp [clockLexLt, h2]))

private theorem siblingLt_irrefl (a : Sibling) : siblingLt a a = false := by
  simp [siblingLt, clockLexLt_irrefl]

private theorem siblingLt_asym {a b : Sibling}
    (h1 : siblingLt a b = true) (h2 : siblingLt b a = true) : False := by
  simp only [siblingLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
  rcases h1 with hlt | ⟨heq, hlex⟩
  · rcases h2 with hlt2 | ⟨heq2, _⟩ <;> omega
  · rcases h2 with hlt2 | ⟨heq2, hlex2⟩
    · omega
    · exact clockLexLt_asym hlex hlex2

private theorem siblingLt_trans {a b c : Sibling}
    (h1 : siblingLt a b = true) (h2 : siblingLt b c = true) : siblingLt a c = true := by
  simp only [siblingLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  rcases h1 with h1v | ⟨h1e, h1c⟩
  · rcases h2 with h2v | ⟨h2e, _⟩
    · exact Or.inl (Nat.lt_trans h1v h2v)
    · exact Or.inl (by omega)
  · rcases h2 with h2v | ⟨h2e, h2c⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h1e.trans h2e, clockLexLt_trans h1c h2c⟩

private theorem siblingLt_trichotomy (a b : Sibling) :
    a = b ∨ siblingLt a b = true ∨ siblingLt b a = true := by
  by_cases hv : a.value = b.value
  · rcases clockLexLt_trichotomy a.versionClock b.versionClock with hc | h1 | h2
    · left; cases a; cases b; simp_all
    · right; left; simp [siblingLt, hv, h1]
    · right; right; simp [siblingLt, hv, h2]
  · right
    by_cases hlt : a.value < b.value
    · left; simp [siblingLt, hlt]
    · right; simp [siblingLt]; omega

private theorem mem_insertSibling {s x : Sibling} {xs : List Sibling} :
    x ∈ insertSibling s xs ↔ x = s ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertSibling]
  | cons t ts ih =>
    simp only [insertSibling]
    split
    · next h =>
      have hst : s = t := beq_iff_eq.mp h
      subst hst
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
        · rintro (rfl | hxs | hxts)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hxs
          · exact Or.inr (Or.inr hxts)
        · rintro (hxs | rfl | hxts)
          · exact Or.inr (Or.inl hxs)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hxts)

private theorem mem_sortDedupSiblings {x : Sibling} {xs : List Sibling} :
    x ∈ sortDedupSiblings xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortDedupSiblings]
  | cons s ss ih => simp [sortDedupSiblings, mem_insertSibling, ih]

private theorem sortedSiblings_insertSibling {s : Sibling} {xs : List Sibling}
    (hxs : SortedSiblings xs) : SortedSiblings (insertSibling s xs) := by
  induction xs with
  | nil => simp [SortedSiblings, insertSibling]
  | cons t ts ih =>
    simp only [insertSibling]
    split
    · exact hxs
    · next hne =>
      split
      · next hst =>
        have ht := (List.pairwise_cons.mp hxs).1
        refine List.pairwise_cons.mpr ⟨?_, hxs⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hyts
        · exact hst
        · exact siblingLt_trans hst (ht y hyts)
      · next hnlt =>
        have hne' : s ≠ t := fun h => hne (beq_iff_eq.mpr h)
        have hts : siblingLt t s = true := by
          rcases siblingLt_trichotomy s t with rfl | h1 | h2
          · exact absurd rfl hne'
          · exact absurd h1 hnlt
          · exact h2
        have hcons := List.pairwise_cons.mp hxs
        refine List.pairwise_cons.mpr ⟨?_, ih hcons.2⟩
        intro y hy
        rw [mem_insertSibling] at hy
        rcases hy with rfl | hyts
        · exact hts
        · exact hcons.1 y hyts

private theorem sortedSiblings_sortDedup (xs : List Sibling) :
    SortedSiblings (sortDedupSiblings xs) := by
  induction xs with
  | nil => simp [SortedSiblings, sortDedupSiblings]
  | cons s ss ih => exact sortedSiblings_insertSibling ih

private theorem sortedSiblings_ext {xs ys : List Sibling}
    (hxs : SortedSiblings xs) (hys : SortedSiblings ys)
    (hmem : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ =>
      have : y ∈ ([] : List Sibling) := (hmem y).mpr (List.mem_cons_self ..)
      simp at this
  | cons x xs' ih =>
    cases ys with
    | nil =>
      have : x ∈ ([] : List Sibling) := (hmem x).mp (List.mem_cons_self ..)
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
          · exact absurd (hcx.1 y hy_xs') (fun h1 => siblingLt_asym h1 (hcy.1 x hx_ys'))
      subst hxy
      congr 1
      apply ih hcx.2 hcy.2
      intro z
      constructor
      · intro hz
        have hne : z ≠ x := by
          intro heq; subst heq
          exact Bool.noConfusion (Eq.trans (siblingLt_irrefl z).symm (hcx.1 z hz))
        have hzy := (hmem z).mp (List.mem_cons_of_mem x hz)
        simp only [List.mem_cons] at hzy
        rcases hzy with rfl | hzy'
        · exact absurd rfl hne
        · exact hzy'
      · intro hz
        have hne : z ≠ x := by
          intro heq; subst heq
          exact Bool.noConfusion (Eq.trans (siblingLt_irrefl z).symm (hcy.1 z hz))
        have hzx := (hmem z).mpr (List.mem_cons_of_mem x hz)
        simp only [List.mem_cons] at hzx
        rcases hzx with rfl | hzx'
        · exact absurd rfl hne
        · exact hzx'

private def bestAbove (s : Sibling) : Sibling → List Sibling → Sibling
  | best, [] => best
  | best, y :: ys =>
      if clockLe s.versionClock y.versionClock && decide (sumClock best.versionClock < sumClock y.versionClock) then
        bestAbove s y ys
      else
        bestAbove s best ys

private theorem bestAbove_spec (s best : Sibling) (ys : List Sibling)
    (hbest_le : clockLe s.versionClock best.versionClock = true) :
    (bestAbove s best ys = best ∨ bestAbove s best ys ∈ ys) ∧
      clockLe s.versionClock (bestAbove s best ys).versionClock = true ∧
      sumClock best.versionClock ≤ sumClock (bestAbove s best ys).versionClock ∧
      ∀ z ∈ ys, clockLe s.versionClock z.versionClock = true →
        sumClock z.versionClock ≤ sumClock (bestAbove s best ys).versionClock := by
  induction ys generalizing best with
  | nil =>
    exact ⟨Or.inl rfl, hbest_le, Nat.le_refl _, fun _ hz => by simp at hz⟩
  | cons y ys' ih =>
    simp only [bestAbove]
    by_cases hcond : (clockLe s.versionClock y.versionClock && decide (sumClock best.versionClock < sumClock y.versionClock)) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hrec := ih y hcond.1
      refine ⟨?_, hrec.2.1, Nat.le_trans (Nat.le_of_lt hcond.2) hrec.2.2.1, ?_⟩
      · rcases hrec.1 with heq | hmem
        · exact Or.inr (by rw [heq]; exact List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem y hmem)
      · intro z hz hsz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hzys
        · exact hrec.2.2.1
        · exact hrec.2.2.2 z hzys hsz
    · simp only [hcond]
      have hrec := ih best hbest_le
      refine ⟨?_, hrec.2.1, hrec.2.2.1, ?_⟩
      · rcases hrec.1 with heq | hmem
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem y hmem)
      · intro z hz hsz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hzys
        · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcond
          have hle_y : sumClock z.versionClock ≤ sumClock best.versionClock :=
            Nat.le_of_not_lt (hcond hsz)
          exact Nat.le_trans hle_y hrec.2.2.1
        · exact hrec.2.2.2 z hzys hsz

private theorem exists_maximal_above (xs : List Sibling) (s : Sibling) (hs : s ∈ xs) :
    ∃ m ∈ xs, clockLe s.versionClock m.versionClock = true ∧
      ∀ z ∈ xs, clockLt m.versionClock z.versionClock = false := by
  have hspec := bestAbove_spec s s xs (clockLe_refl _)
  have hm_mem : bestAbove s s xs ∈ xs := by
    rcases hspec.1 with heq | hmem
    · rw [heq]; exact hs
    · exact hmem
  refine ⟨bestAbove s s xs, hm_mem, hspec.2.1, ?_⟩
  intro z hz
  cases hlt : clockLt (bestAbove s s xs).versionClock z.versionClock with
  | false => rfl
  | true =>
    exfalso
    have hle_mz : clockLe (bestAbove s s xs).versionClock z.versionClock = true :=
      (Bool.and_eq_true _ _ |>.mp hlt).1
    have hle_sz : clockLe s.versionClock z.versionClock = true :=
      clockLe_trans hspec.2.1 hle_mz
    have hsum_le : sumClock z.versionClock ≤ sumClock (bestAbove s s xs).versionClock :=
      hspec.2.2.2 z hz hle_sz
    have hsum_lt : sumClock (bestAbove s s xs).versionClock < sumClock z.versionClock :=
      clockLt_sum_lt hlt
    omega

private theorem mem_pruneSiblings {n : Nat} {xs : List Sibling} {s : Sibling} :
    s ∈ pruneSiblings n xs ↔
      s ∈ xs.map (normalizeSibling n) ∧
        ∀ y ∈ xs.map (normalizeSibling n), clockLt s.versionClock y.versionClock = false := by
  simp only [pruneSiblings, mem_sortDedupSiblings, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false]
  constructor
  · rintro ⟨hs, hno⟩
    exact ⟨hs, fun y hy => by
      cases h : clockLt s.versionClock y.versionClock with
      | false => rfl
      | true => exact False.elim (hno y hy h)⟩
  · rintro ⟨hs, hno⟩
    exact ⟨hs, fun y hy => by rw [hno y hy]; decide⟩

private theorem sortedSiblings_pruneSiblings (n : Nat) (xs : List Sibling) :
    SortedSiblings (pruneSiblings n xs) :=
  sortedSiblings_sortDedup _

theorem clockLt_strict_partial_order (a b c : List Nat) :
    clockLt a a = false ∧
      (clockLt a b = true → clockLt b a = false) ∧
      (clockLt a b = true → clockLt b c = true → clockLt a c = true) := by
  refine ⟨clockLt_irrefl_thm a, ?_, clockLt_trans_thm⟩
  intro hab
  cases hba : clockLt b a with
  | false => rfl
  | true =>
    have hsum1 := clockLt_sum_lt hab
    have hsum2 := clockLt_sum_lt hba
    omega

theorem pruneSiblings_antichain (n : Nat) (xs : List Sibling) :
    (∀ s ∈ pruneSiblings n xs, s.versionClock.length = n) ∧
      (∀ a ∈ pruneSiblings n xs, ∀ b ∈ pruneSiblings n xs,
        clockLt a.versionClock b.versionClock = false) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hmem := (mem_pruneSiblings.mp hs).1
    rw [List.mem_map] at hmem
    rcases hmem with ⟨x, _, rfl⟩
    exact normalizeClock_length n x.versionClock
  · intro a ha b hb
    have h1 := (mem_pruneSiblings.mp ha).2
    have hb_mem := (mem_pruneSiblings.mp hb).1
    exact h1 b hb_mem

theorem mergeSiblings_preserves_concurrent (n : Nat) (a b : List Sibling) (x : Sibling)
    (hx : x ∈ a)
    (hconc : ∀ y ∈ a ++ b, clockLt (normalizeClock n x.versionClock) (normalizeClock n y.versionClock) = false) :
    normalizeSibling n x ∈ mergeSiblings n a b := by
  refine mem_pruneSiblings.mpr ⟨?_, ?_⟩
  · exact List.mem_map.mpr ⟨x, List.mem_append_left b hx, rfl⟩
  · intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩
    exact hconc z hz

theorem mergeSiblings_idempotent (n : Nat) (xs : List Sibling) :
    mergeSiblings n (pruneSiblings n xs) (pruneSiblings n xs) = pruneSiblings n xs := by
  apply sortedSiblings_ext (sortedSiblings_pruneSiblings n _) (sortedSiblings_pruneSiblings n _)
  intro s
  constructor
  · intro hs
    have hm := mem_pruneSiblings.mp hs
    rw [List.mem_map] at hm
    rcases hm with ⟨⟨x, hx, heq⟩, _⟩
    have hx_app : x ∈ pruneSiblings n xs := by
      rcases List.mem_append.mp hx with h | h <;> exact h
    have hx_norm := (mem_pruneSiblings.mp hx_app).1
    rw [List.mem_map] at hx_norm
    rcases hx_norm with ⟨y, _, rfl⟩
    have heq' : normalizeSibling n y = s := by
      rw [← heq, normalizeSibling_idempotent]
    subst heq'
    exact hx_app
  · intro hs
    have hnorm : normalizeSibling n s = s := by
      have hs1 := (mem_pruneSiblings.mp hs).1
      rw [List.mem_map] at hs1
      rcases hs1 with ⟨y, _, rfl⟩
      exact normalizeSibling_idempotent n y
    refine mem_pruneSiblings.mpr ⟨?_, ?_⟩
    · exact List.mem_map.mpr ⟨s, List.mem_append_left _ hs, hnorm⟩
    · intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩
      have hz' : z ∈ pruneSiblings n xs := by
        rcases List.mem_append.mp hz with h | h <;> exact h
      have hznorm : normalizeSibling n z = z := by
        have hz1 := (mem_pruneSiblings.mp hz').1
        rw [List.mem_map] at hz1
        rcases hz1 with ⟨w, _, rfl⟩
        exact normalizeSibling_idempotent n w
      rw [hznorm]
      exact (pruneSiblings_antichain n xs).2 s hs z hz'

theorem mergeSiblings_commutative (n : Nat) (a b : List Sibling) :
    mergeSiblings n a b = mergeSiblings n b a := by
  apply sortedSiblings_ext (sortedSiblings_pruneSiblings n _) (sortedSiblings_pruneSiblings n _)
  intro s
  have happ : ∀ y, y ∈ (a ++ b).map (normalizeSibling n) ↔ y ∈ (b ++ a).map (normalizeSibling n) := by
    intro y
    simp [List.mem_map, List.mem_append, or_comm]
  constructor
  · intro hs
    have hm := mem_pruneSiblings.mp hs
    exact mem_pruneSiblings.mpr ⟨(happ s).mp hm.1, fun y hy => hm.2 y ((happ y).mpr hy)⟩
  · intro hs
    have hm := mem_pruneSiblings.mp hs
    exact mem_pruneSiblings.mpr ⟨(happ s).mpr hm.1, fun y hy => hm.2 y ((happ y).mp hy)⟩

theorem mergeSiblings_associative (n : Nat) (a b c : List Sibling) :
    mergeSiblings n (mergeSiblings n a b) c = mergeSiblings n a (mergeSiblings n b c) := by
  apply sortedSiblings_ext (sortedSiblings_pruneSiblings n _) (sortedSiblings_pruneSiblings n _)
  have hnorm_in : ∀ (xs : List Sibling) (s : Sibling),
      s ∈ xs.map (normalizeSibling n) → normalizeSibling n s = s := by
    intro xs s hs
    rw [List.mem_map] at hs
    rcases hs with ⟨w, _, rfl⟩
    exact normalizeSibling_idempotent n w
  have hchar : ∀ x y z s,
      s ∈ pruneSiblings n (pruneSiblings n (x ++ y) ++ z) ↔
        s ∈ (x ++ y ++ z).map (normalizeSibling n) ∧
          ∀ u ∈ (x ++ y ++ z).map (normalizeSibling n), clockLt s.versionClock u.versionClock = false := by
    intro x y z s
    constructor
    · intro hs
      have hm := mem_pruneSiblings.mp hs
      have hs_in_ab_c : s ∈ (pruneSiblings n (x ++ y)).map (normalizeSibling n) ∨ s ∈ z.map (normalizeSibling n) := by
        simpa [List.map_append, List.mem_append] using hm.1
      have hs_norm : normalizeSibling n s = s := by
        rcases hs_in_ab_c with h1 | h2
        · exact hnorm_in _ s h1
        · exact hnorm_in _ s h2
      have hs_in_all : s ∈ (x ++ y ++ z).map (normalizeSibling n) := by
        rcases hs_in_ab_c with h1 | h2
        · rw [List.mem_map] at h1
          rcases h1 with ⟨w, hw, rfl⟩
          have hw_in := (mem_pruneSiblings.mp hw).1
          rw [hnorm_in _ w hw_in]
          simp only [List.map_append, List.mem_append] at hw_in ⊢
          exact Or.inl hw_in
        · simp only [List.map_append, List.mem_append]
          exact Or.inr h2
      refine ⟨hs_in_all, ?_⟩
      intro u hu
      simp only [List.map_append, List.mem_append] at hu
      rcases hu with hxy | hz_mem
      · have hu_xy : u ∈ (x ++ y).map (normalizeSibling n) := by
          simpa [List.map_append, List.mem_append] using hxy
        rcases exists_maximal_above ((x ++ y).map (normalizeSibling n)) u hu_xy with ⟨m, hm_mem, hm_le, hm_max⟩
        have hm_pruned : m ∈ pruneSiblings n (x ++ y) := mem_pruneSiblings.mpr ⟨hm_mem, hm_max⟩
        have hm_norm : normalizeSibling n m = m := hnorm_in _ m hm_mem
        have hm_in_lhs : m ∈ (pruneSiblings n (x ++ y) ++ z).map (normalizeSibling n) := by
          simp only [List.map_append, List.mem_append]
          exact Or.inl (List.mem_map.mpr ⟨m, hm_pruned, hm_norm⟩)
        have hnot_lt_sm := hm.2 m hm_in_lhs
        cases hsu : clockLt s.versionClock u.versionClock with
        | false => rfl
        | true =>
          exfalso
          simp only [clockLt, Bool.and_eq_true, Bool.not_eq_true'] at hsu
          have hle_sm : clockLe s.versionClock m.versionClock = true := clockLe_trans hsu.1 hm_le
          have hlt_sm : clockLt s.versionClock m.versionClock = true := by
            simp only [clockLt, hle_sm, Bool.true_and, Bool.not_eq_true']
            cases hms : clockLe m.versionClock s.versionClock with
            | false => rfl
            | true =>
              have hus := clockLe_trans hm_le hms
              rw [hsu.2] at hus
              cases hus
          rw [hnot_lt_sm] at hlt_sm
          cases hlt_sm
      · have hu_lhs : u ∈ (pruneSiblings n (x ++ y) ++ z).map (normalizeSibling n) := by
          simp only [List.map_append, List.mem_append]
          exact Or.inr hz_mem
        exact hm.2 u hu_lhs
    · rintro ⟨hs_in_all, hmax⟩
      have hs_in_lhs : s ∈ (pruneSiblings n (x ++ y) ++ z).map (normalizeSibling n) := by
        simp only [List.map_append, List.mem_append] at hs_in_all ⊢
        rcases hs_in_all with (hx | hy) | hz
        · have hs_xy : s ∈ (x ++ y).map (normalizeSibling n) := by
            simp only [List.map_append, List.mem_append]; exact Or.inl hx
          have hs_pruned : s ∈ pruneSiblings n (x ++ y) := by
            refine mem_pruneSiblings.mpr ⟨hs_xy, fun u hu => hmax u ?_⟩
            simp only [List.map_append, List.mem_append] at hu ⊢
            exact Or.inl hu
          exact Or.inl (List.mem_map.mpr ⟨s, hs_pruned, hnorm_in _ s hs_xy⟩)
        · have hs_xy : s ∈ (x ++ y).map (normalizeSibling n) := by
            simp only [List.map_append, List.mem_append]; exact Or.inr hy
          have hs_pruned : s ∈ pruneSiblings n (x ++ y) := by
            refine mem_pruneSiblings.mpr ⟨hs_xy, fun u hu => hmax u ?_⟩
            simp only [List.map_append, List.mem_append] at hu ⊢
            exact Or.inl hu
          exact Or.inl (List.mem_map.mpr ⟨s, hs_pruned, hnorm_in _ s hs_xy⟩)
        · exact Or.inr hz
      refine mem_pruneSiblings.mpr ⟨hs_in_lhs, ?_⟩
      intro u hu
      simp only [List.map_append, List.mem_append] at hu
      rcases hu with h1 | h2
      · rw [List.mem_map] at h1
        rcases h1 with ⟨w, hw, rfl⟩
        have hw1 := (mem_pruneSiblings.mp hw).1
        rw [hnorm_in _ w hw1]
        simp only [List.map_append, List.mem_append] at hw1
        apply hmax w
        simp only [List.map_append, List.mem_append]
        exact Or.inl hw1
      · apply hmax u
        simp only [List.map_append, List.mem_append]
        exact Or.inr h2
  intro s
  have h1 := hchar a b c s
  have h2 := hchar b c a s
  have hcomm_bc_a : pruneSiblings n (a ++ mergeSiblings n b c) =
      pruneSiblings n (mergeSiblings n b c ++ a) :=
    mergeSiblings_commutative n a (mergeSiblings n b c)
  rw [hcomm_bc_a]
  dsimp only [mergeSiblings] at h1 h2 ⊢
  rw [h1, h2]
  have happ_eq : ∀ u, u ∈ (a ++ b ++ c).map (normalizeSibling n) ↔ u ∈ (b ++ c ++ a).map (normalizeSibling n) := by
    intro u
    simp only [List.map_append, List.mem_append]
    constructor
    · rintro ((ha | hb) | hc)
      · exact Or.inr ha
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hc)
    · rintro ((hb | hc) | ha)
      · exact Or.inl (Or.inr hb)
      · exact Or.inr hc
      · exact Or.inl (Or.inl ha)
  constructor
  · rintro ⟨hs, hmax⟩
    exact ⟨(happ_eq s).mp hs, fun u hu => hmax u ((happ_eq u).mpr hu)⟩
  · rintro ⟨hs, hmax⟩
    exact ⟨(happ_eq s).mpr hs, fun u hu => hmax u ((happ_eq u).mp hu)⟩

private theorem countOutcome_sum (steps : List RegisterStep) :
    countOutcome StepOutcome.applied steps + countOutcome StepOutcome.rejected steps = steps.length := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    cases h : s.outcome <;> simp [countOutcome, h] at ih ⊢ <;> omega

theorem evaluate_accounting (input : SpecInput) :
    let out := evaluate input
    out.effectiveNodeCount ≤ maxReplicas ∧
      out.steps.length = input.operations.length ∧
      out.appliedCount + out.rejectedCount = input.operations.length ∧
      (∀ s ∈ out.finalSiblings, s.versionClock.length = out.effectiveNodeCount) ∧
      (∀ a ∈ out.finalSiblings, ∀ b ∈ out.finalSiblings,
        clockLt a.versionClock b.versionClock = false) ∧
      out.finalValues = valuesOf out.finalSiblings := by
  have hlen : ∀ n st ops, (runSteps n st ops).2.length = ops.length := by
    intro n st ops
    induction ops generalizing st with
    | nil => rfl
    | cons _ _ ih => simp [runSteps, ih]
  have hinv_inc : ∀ c k, (incAt c k).length = c.length := by
    intro c k
    induction c generalizing k with
    | nil => rfl
    | cons _ _ ih =>
      cases k with
      | zero => rfl
      | succ k' => simp [incAt, ih]
  have hinv_max : ∀ a b, a.length = b.length → (maxClockPairwise a b).length = a.length := by
    intro a b hlen_eq
    induction a generalizing b with
    | nil => cases b <;> simp_all [maxClockPairwise]
    | cons x xs ih =>
      cases b with
      | nil => simp at hlen_eq
      | cons y ys =>
        simp only [List.length_cons] at hlen_eq
        simp [maxClockPairwise, ih ys (Nat.succ.inj hlen_eq)]
  have hinv_mergeAll : ∀ n xs, (mergeAllClocks n xs).length = n := by
    intro n xs
    dsimp only [mergeAllClocks]
    have hfold : ∀ acc : List Nat, acc.length = n →
        (xs.foldl (fun a s => maxClockPairwise a (normalizeClock n s.versionClock)) acc).length = n := by
      intro acc hacc
      induction xs generalizing acc with
      | nil => exact hacc
      | cons s ss ih =>
        apply ih
        rw [hinv_max acc (normalizeClock n s.versionClock) (by rw [hacc, normalizeClock_length])]
        exact hacc
    exact hfold (normalizeClock n []) (normalizeClock_length n [])
  have hinv_step : ∀ n st op,
      ((∀ s ∈ st, s.versionClock.length = n) ∧
        (∀ a ∈ st, ∀ b ∈ st, clockLt a.versionClock b.versionClock = false)) →
      ((∀ s ∈ (step n st op).1, s.versionClock.length = n) ∧
        (∀ a ∈ (step n st op).1, ∀ b ∈ (step n st op).1, clockLt a.versionClock b.versionClock = false)) := by
    intro n st op ⟨hLen, hAnti⟩
    cases hkind : op.kind
    · simp only [step, hkind]
      by_cases hr : op.replica < n
      · simp only [hr, ↓reduceIte]
        by_cases hceil : getAt (mergeAllClocks n st) op.replica < OracleWire.maxSafeInt
        · simp only [hceil, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · intro s hs
            simp only [List.mem_singleton] at hs
            subst hs
            rw [hinv_inc, hinv_mergeAll]
          · intro a ha b hb
            simp only [List.mem_singleton] at ha hb
            subst ha; subst hb
            exact clockLt_irrefl_thm _
        · simp only [hceil, ↓reduceIte]
          exact ⟨hLen, hAnti⟩
      · simp only [hr, ↓reduceIte]
        exact ⟨hLen, hAnti⟩
    · simp only [step, hkind]
      exact pruneSiblings_antichain n (st ++ op.peer)
  have hinv_run : ∀ n st ops,
      ((∀ s ∈ st, s.versionClock.length = n) ∧
        (∀ a ∈ st, ∀ b ∈ st, clockLt a.versionClock b.versionClock = false)) →
      ((∀ s ∈ (runSteps n st ops).1, s.versionClock.length = n) ∧
        (∀ a ∈ (runSteps n st ops).1, ∀ b ∈ (runSteps n st ops).1, clockLt a.versionClock b.versionClock = false)) := by
    intro n st ops hinit
    induction ops generalizing st with
    | nil => exact hinit
    | cons op rest ih =>
      simp only [runSteps]
      exact ih (step n st op).1 (hinv_step n st op hinit)
  dsimp only [evaluate]
  have hrun := hinv_run (Nat.min maxReplicas input.nodeCount)
    (pruneSiblings (Nat.min maxReplicas input.nodeCount) input.initial)
    input.operations
    (pruneSiblings_antichain (Nat.min maxReplicas input.nodeCount) input.initial)
  refine ⟨Nat.min_le_left _ _, hlen _ _ _, ?_, hrun.1, hrun.2, rfl⟩
  rw [countOutcome_sum, hlen]

private def ClockSafe (c : List Nat) : Prop :=
  ∀ n ∈ c, n ≤ OracleWire.maxSafeInt

private theorem clockSafe_normalize (n : Nat) (c : List Nat) (h : ClockSafe c) :
    ClockSafe (normalizeClock n c) := by
  induction n generalizing c with
  | zero => simp [ClockSafe, normalizeClock]
  | succ n ih =>
    cases c with
    | nil =>
      intro x hx
      simp only [normalizeClock, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.zero_le _
      · exact ih [] h x hx
    | cons y ys =>
      intro x hx
      simp only [normalizeClock, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h x (by simp)
      · exact ih ys (fun z hz => h z (by simp [hz])) x hx

private theorem clockSafe_max (a b : List Nat) (ha : ClockSafe a) (hb : ClockSafe b) :
    ClockSafe (maxClockPairwise a b) := by
  induction a generalizing b with
  | nil => simpa [maxClockPairwise] using hb
  | cons x xs ih =>
    cases b with
    | nil => simpa [maxClockPairwise] using ha
    | cons y ys =>
      intro z hz
      simp only [maxClockPairwise, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Nat.max_le.mpr ⟨ha x (by simp), hb y (by simp)⟩
      · exact ih ys (fun w hw => ha w (by simp [hw])) (fun w hw => hb w (by simp [hw])) z hz

private theorem clockSafe_incAt (c : List Nat) (k : Nat) (h : ClockSafe c)
    (hk : getAt c k < OracleWire.maxSafeInt) : ClockSafe (incAt c k) := by
  induction c generalizing k with
  | nil => simp [ClockSafe, incAt]
  | cons x xs ih =>
    have hxs : ClockSafe xs := fun w hw => h w (by simp [hw])
    intro z hz
    cases k with
    | zero =>
      simp only [incAt, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hk
      · exact hxs z hz
    | succ k =>
      simp only [incAt, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h z (by simp)
      · exact ih k hxs hk z hz

private theorem clockSafe_mergeAll (n : Nat) (xs : List Sibling)
    (h : ∀ s ∈ xs, ClockSafe s.versionClock) : ClockSafe (mergeAllClocks n xs) := by
  have hfold : ∀ acc : List Nat, ClockSafe acc →
      ClockSafe (xs.foldl (fun a s => maxClockPairwise a (normalizeClock n s.versionClock)) acc) := by
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons s ss ih =>
      intro acc hacc
      exact ih (fun t ht => h t (by simp [ht])) _
        (clockSafe_max _ _ hacc (clockSafe_normalize n _ (h s (by simp))))
  exact hfold _ (clockSafe_normalize n [] (by simp [ClockSafe]))

private theorem clockSafe_prune (n : Nat) (xs : List Sibling)
    (h : ∀ s ∈ xs, ClockSafe s.versionClock) :
    ∀ s ∈ pruneSiblings n xs, ClockSafe s.versionClock := by
  intro s hs
  simp only [pruneSiblings, mem_sortDedupSiblings, List.mem_filter, List.mem_map] at hs
  obtain ⟨⟨t, ht, rfl⟩, _⟩ := hs
  exact clockSafe_normalize n _ (h t ht)

private theorem clockSafe_run (n : Nat) (ops : List RegisterOp) (st : List Sibling)
    (hst : ∀ s ∈ st, ClockSafe s.versionClock)
    (hops : ∀ op ∈ ops, ∀ s ∈ op.peer, ClockSafe s.versionClock) :
    ∀ s ∈ (runSteps n st ops).1, ClockSafe s.versionClock := by
  induction ops generalizing st with
  | nil => exact hst
  | cons op rest ih =>
    refine ih (step n st op).1 ?_ (fun o ho => hops o (by simp [ho]))
    cases hkind : op.kind
    · simp only [step, hkind]
      split
      · split
        · rename_i hlt
          intro s hs
          simp only [List.mem_singleton] at hs
          subst hs
          exact clockSafe_incAt _ _ (clockSafe_mergeAll n st hst) hlt
        · exact hst
      · exact hst
    · simp only [step, hkind]
      refine clockSafe_prune n (st ++ op.peer) (fun s hs => ?_)
      rcases List.mem_append.mp hs with hs | hs
      · exact hst s hs
      · exact hops op (by simp) s hs

/-- No counter ever gets larger than the largest number that is safe in JSON. -/
theorem evaluate_counters_stay_safe (input : SpecInput)
    (hinit : ∀ s ∈ input.initial, ∀ n ∈ s.versionClock, n ≤ OracleWire.maxSafeInt)
    (hpeers : ∀ op ∈ input.operations, ∀ s ∈ op.peer, ∀ n ∈ s.versionClock,
      n ≤ OracleWire.maxSafeInt) :
    ∀ s ∈ (evaluate input).finalSiblings, ∀ n ∈ s.versionClock, n ≤ OracleWire.maxSafeInt :=
  clockSafe_run _ input.operations _ (clockSafe_prune _ input.initial hinit) hpeers

private theorem getAt_eq_getD (a : List Nat) (k : Nat) : getAt a k = a.getD k 0 := by
  induction a generalizing k with
  | nil => simp [getAt]
  | cons x xs ih => cases k <;> simp [getAt, ih]

private theorem getAt_max_left (a b : List Nat) (k : Nat) :
    a.getD k 0 ≤ getAt (maxClockPairwise a b) k := by
  induction a generalizing b k with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp [maxClockPairwise, getAt_eq_getD]
    | cons y ys =>
      cases k with
      | zero => simpa [maxClockPairwise, getAt] using Nat.le_max_left x y
      | succ k => simpa [maxClockPairwise, getAt] using ih ys k

private theorem getAt_max_right (a b : List Nat) (k : Nat) :
    b.getD k 0 ≤ getAt (maxClockPairwise a b) k := by
  induction a generalizing b k with
  | nil => simp [maxClockPairwise, getAt_eq_getD]
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      cases k with
      | zero => simpa [maxClockPairwise, getAt] using Nat.le_max_right x y
      | succ k => simpa [maxClockPairwise, getAt] using ih ys k

private theorem normalizeClock_of_length (c : List Nat) : normalizeClock c.length c = c := by
  induction c with
  | nil => rfl
  | cons x xs ih => simp [normalizeClock, ih]

private theorem getD_le_mergeAll (n : Nat) (xs : List Sibling) (s : Sibling) (hs : s ∈ xs)
    (hlen : s.versionClock.length = n) (k : Nat) :
    s.versionClock.getD k 0 ≤ getAt (mergeAllClocks n xs) k := by
  have hgrow : ∀ (ys : List Sibling) (acc : List Nat), acc.getD k 0 ≤
      getAt (ys.foldl (fun a t => maxClockPairwise a (normalizeClock n t.versionClock)) acc) k := by
    intro ys
    induction ys with
    | nil => intro acc; simp [getAt_eq_getD]
    | cons t ts ih =>
      intro acc
      refine Nat.le_trans (getAt_max_left acc (normalizeClock n t.versionClock) k) ?_
      rw [getAt_eq_getD]
      exact ih _
  have hfold : ∀ (ys : List Sibling) (acc : List Nat), s ∈ ys → s.versionClock.getD k 0 ≤
      getAt (ys.foldl (fun a t => maxClockPairwise a (normalizeClock n t.versionClock)) acc) k := by
    intro ys
    induction ys with
    | nil => intro acc h; simp at h
    | cons t ts ih =>
      intro acc h
      rcases List.mem_cons.mp h with rfl | h
      · have hmax := getAt_max_right acc (normalizeClock n s.versionClock) k
        have hnorm : normalizeClock n s.versionClock = s.versionClock := by
          rw [← hlen, normalizeClock_of_length]
        rw [hnorm] at hmax
        refine Nat.le_trans hmax ?_
        rw [getAt_eq_getD, List.foldl_cons, hnorm]
        exact hgrow ts _
      · exact ih _ h
  exact hfold xs _ hs

/-- A write is rejected, and changes nothing, when the counter of its replica is already at the
largest number that is safe in JSON. -/
theorem evaluate_write_at_limit_rejected (input : SpecInput) (op : RegisterOp)
    (hops : input.operations = [op]) (hwrite : op.kind = RegisterOpKind.write)
    (hfull : ∃ s ∈ (evaluate { input with operations := [] }).finalSiblings,
      OracleWire.maxSafeInt ≤ s.versionClock.getD op.replica 0) :
    (evaluate input).rejectedCount = 1 ∧
      (evaluate input).finalSiblings =
        (evaluate { input with operations := [] }).finalSiblings := by
  obtain ⟨s, hs, hge⟩ := hfull
  have hlen := (evaluate_accounting { input with operations := [] }).2.2.2.1 s hs
  simp only [evaluate, runSteps] at hs hlen
  have hle := getD_le_mergeAll _ _ s hs hlen op.replica
  have hnot : ¬ getAt (mergeAllClocks (Nat.min maxReplicas input.nodeCount)
      (pruneSiblings (Nat.min maxReplicas input.nodeCount) input.initial)) op.replica <
        OracleWire.maxSafeInt := Nat.not_lt_of_ge (Nat.le_trans hge hle)
  simp only [evaluate, hops, runSteps, step, hwrite, hnot, ↓reduceIte]
  split <;> simp [countOutcome]

end Specs.MvRegister
