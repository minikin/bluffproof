import Lean.Data.Json
import Specs.OracleWire

namespace Specs.RingBuffer

open Lean (FromJson Json ToJson)

inductive OpKind where
  | push
  | pushOverwrite
  | pop
  deriving Repr, DecidableEq, FromJson, ToJson

structure RingOp where
  kind : OpKind
  value : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive StepOutcome where
  | pushed
  | overwritten
  | popped
  | rejectedFull
  | rejectedEmpty
  deriving Repr, DecidableEq, FromJson, ToJson

structure StepRecord where
  kind : OpKind
  outcome : StepOutcome
  hasValue : Bool
  value : Nat
  len : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  capacity : Nat
  ops : List RingOp
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  finalItems : List Nat
  finalLen : Nat
  poppedValues : List Nat
  droppedValues : List Nat
  steps : List StepRecord
  pushedCount : Nat
  overwrittenCount : Nat
  poppedCount : Nat
  rejectedCount : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def step (cap : Nat) (items : List Nat) (op : RingOp) : List Nat × StepRecord :=
  match op.kind with
  | OpKind.push =>
      if items.length < cap then
        let nextItems := items ++ [op.value]
        ( nextItems
        , { kind := op.kind
            outcome := StepOutcome.pushed
            hasValue := false
            value := 0
            len := nextItems.length } )
      else
        ( items
        , { kind := op.kind
            outcome := StepOutcome.rejectedFull
            hasValue := false
            value := 0
            len := items.length } )
  | OpKind.pushOverwrite =>
      if cap == 0 then
        ( items
        , { kind := op.kind
            outcome := StepOutcome.rejectedFull
            hasValue := false
            value := 0
            len := items.length } )
      else if items.length < cap then
        let nextItems := items ++ [op.value]
        ( nextItems
        , { kind := op.kind
            outcome := StepOutcome.pushed
            hasValue := false
            value := 0
            len := nextItems.length } )
      else
        match items with
        | [] =>
            ( []
            , { kind := op.kind
                outcome := StepOutcome.rejectedFull
                hasValue := false
                value := 0
                len := 0 } )
        | oldest :: rest =>
            let nextItems := rest ++ [op.value]
            ( nextItems
            , { kind := op.kind
                outcome := StepOutcome.overwritten
                hasValue := true
                value := oldest
                len := nextItems.length } )
  | OpKind.pop =>
      match items with
      | [] =>
          ( []
          , { kind := op.kind
              outcome := StepOutcome.rejectedEmpty
              hasValue := false
              value := 0
              len := 0 } )
      | oldest :: rest =>
          ( rest
          , { kind := op.kind
              outcome := StepOutcome.popped
              hasValue := true
              value := oldest
              len := rest.length } )

def runOps (cap : Nat) (items : List Nat) : List RingOp → List Nat × List StepRecord
  | [] => (items, [])
  | op :: rest =>
      let (items', rec) := step cap items op
      let (finalItems, recs) := runOps cap items' rest
      (finalItems, rec :: recs)

def extractValues (target : StepOutcome) : List StepRecord → List Nat
  | [] => []
  | r :: rest =>
      if r.outcome == target then
        r.value :: extractValues target rest
      else
        extractValues target rest

def countOutcome (target : StepOutcome) (recs : List StepRecord) : Nat :=
  (recs.filter (fun r => decide (r.outcome = target))).length

def countRejected (recs : List StepRecord) : Nat :=
  (recs.filter (fun r =>
    decide (r.outcome = StepOutcome.rejectedFull ∨ r.outcome = StepOutcome.rejectedEmpty))).length

def evaluate (input : SpecInput) : SpecOutput :=
  let (finalItems, steps) := runOps input.capacity [] input.ops
  { finalItems := finalItems
    finalLen := finalItems.length
    poppedValues := extractValues StepOutcome.popped steps
    droppedValues := extractValues StepOutcome.overwritten steps
    steps := steps
    pushedCount := countOutcome StepOutcome.pushed steps
    overwrittenCount := countOutcome StepOutcome.overwritten steps
    poppedCount := countOutcome StepOutcome.popped steps
    rejectedCount := countRejected steps }

private def checkSafeNatField (ctx field : String) (j : Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← Lean.fromJson? (α := Nat) val
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["capacity", "ops"] j
  checkSafeNatField "payload" "capacity" j
  let opsJson ← OracleWire.getObjField "payload" "ops" j
  let opElems ← OracleWire.getArrElems "ops" opsJson
  for (item, idx) in opElems.zipIdx do
    let ctx := s!"ops[{idx}]"
    OracleWire.checkExactKeys ctx ["kind", "value"] item
    OracleWire.requireStrField ctx "kind" item
    let kindJson ← OracleWire.getObjField ctx "kind" item
    let _ ← Lean.fromJson? (α := OpKind) kindJson
    checkSafeNatField ctx "value" item
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { capacity := 3
        ops :=
          [ { kind := OpKind.push, value := 10 }
          , { kind := OpKind.push, value := 20 }
          , { kind := OpKind.push, value := 30 }
          , { kind := OpKind.push, value := 40 }
          , { kind := OpKind.pushOverwrite, value := 50 }
          , { kind := OpKind.pop, value := 0 }
          , { kind := OpKind.pop, value := 0 }
          , { kind := OpKind.pop, value := 0 }
          , { kind := OpKind.pop, value := 0 } ] } =
      { finalItems := []
        finalLen := 0
        poppedValues := [20, 30, 50]
        droppedValues := [10]
        steps :=
          [ { kind := OpKind.push, outcome := StepOutcome.pushed, hasValue := false, value := 0, len := 1 }
          , { kind := OpKind.push, outcome := StepOutcome.pushed, hasValue := false, value := 0, len := 2 }
          , { kind := OpKind.push, outcome := StepOutcome.pushed, hasValue := false, value := 0, len := 3 }
          , { kind := OpKind.push, outcome := StepOutcome.rejectedFull, hasValue := false, value := 0, len := 3 }
          , { kind := OpKind.pushOverwrite, outcome := StepOutcome.overwritten, hasValue := true, value := 10, len := 3 }
          , { kind := OpKind.pop, outcome := StepOutcome.popped, hasValue := true, value := 20, len := 2 }
          , { kind := OpKind.pop, outcome := StepOutcome.popped, hasValue := true, value := 30, len := 1 }
          , { kind := OpKind.pop, outcome := StepOutcome.popped, hasValue := true, value := 50, len := 0 }
          , { kind := OpKind.pop, outcome := StepOutcome.rejectedEmpty, hasValue := false, value := 0, len := 0 } ]
        pushedCount := 3
        overwrittenCount := 1
        poppedCount := 3
        rejectedCount := 2 } := by
  decide

example :
    evaluate
      { capacity := 0
        ops :=
          [ { kind := OpKind.push, value := 1 }
          , { kind := OpKind.pushOverwrite, value := 2 }
          , { kind := OpKind.pop, value := 0 } ] } =
      { finalItems := []
        finalLen := 0
        poppedValues := []
        droppedValues := []
        steps :=
          [ { kind := OpKind.push, outcome := StepOutcome.rejectedFull, hasValue := false, value := 0, len := 0 }
          , { kind := OpKind.pushOverwrite, outcome := StepOutcome.rejectedFull, hasValue := false, value := 0, len := 0 }
          , { kind := OpKind.pop, outcome := StepOutcome.rejectedEmpty, hasValue := false, value := 0, len := 0 } ]
        pushedCount := 0
        overwrittenCount := 0
        poppedCount := 0
        rejectedCount := 3 } := by
  decide

example :
    evaluate
      { capacity := 2
        ops :=
          [ { kind := OpKind.pushOverwrite, value := 7 }
          , { kind := OpKind.pushOverwrite, value := 8 }
          , { kind := OpKind.pushOverwrite, value := 9 }
          , { kind := OpKind.pop, value := 0 } ] } =
      { finalItems := [9]
        finalLen := 1
        poppedValues := [8]
        droppedValues := [7]
        steps :=
          [ { kind := OpKind.pushOverwrite, outcome := StepOutcome.pushed, hasValue := false, value := 0, len := 1 }
          , { kind := OpKind.pushOverwrite, outcome := StepOutcome.pushed, hasValue := false, value := 0, len := 2 }
          , { kind := OpKind.pushOverwrite, outcome := StepOutcome.overwritten, hasValue := true, value := 7, len := 2 }
          , { kind := OpKind.pop, outcome := StepOutcome.popped, hasValue := true, value := 8, len := 1 } ]
        pushedCount := 2
        overwrittenCount := 1
        poppedCount := 1
        rejectedCount := 0 } := by
  decide

example :
    evaluate
      { capacity := 9007199254740991
        ops :=
          [ { kind := OpKind.push, value := 9007199254740991 }
          , { kind := OpKind.pushOverwrite, value := 42 }
          , { kind := OpKind.pop, value := 0 } ] } =
      { finalItems := [42]
        finalLen := 1
        poppedValues := [9007199254740991]
        droppedValues := []
        steps :=
          [ { kind := OpKind.push, outcome := StepOutcome.pushed, hasValue := false, value := 0, len := 1 }
          , { kind := OpKind.pushOverwrite, outcome := StepOutcome.pushed, hasValue := false, value := 0, len := 2 }
          , { kind := OpKind.pop, outcome := StepOutcome.popped, hasValue := true, value := 9007199254740991, len := 1 } ]
        pushedCount := 2
        overwrittenCount := 0
        poppedCount := 1
        rejectedCount := 0 } := by
  simp [evaluate, runOps, step, extractValues, countOutcome, countRejected]

theorem evaluate_empty_ops (capacity : Nat) :
    evaluate { capacity := capacity, ops := [] } =
      { finalItems := []
        finalLen := 0
        poppedValues := []
        droppedValues := []
        steps := []
        pushedCount := 0
        overwrittenCount := 0
        poppedCount := 0
        rejectedCount := 0 } := by
  rfl

theorem step_preserves_bound (cap : Nat) (items : List Nat) (op : RingOp)
    (hlen : items.length ≤ cap) :
    (step cap items op).1.length ≤ cap ∧
      (step cap items op).2.len = (step cap items op).1.length := by
  rcases op with ⟨kind, val⟩
  cases kind
  · unfold step
    dsimp only
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      exact ⟨by omega, trivial⟩
    · exact ⟨hlen, rfl⟩
  · unfold step
    dsimp only
    split
    · exact ⟨hlen, rfl⟩
    · split
      · simp only [List.length_append, List.length_cons, List.length_nil]
        exact ⟨by omega, trivial⟩
      · cases items with
        | nil => exact ⟨Nat.zero_le _, rfl⟩
        | cons oldest rest =>
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
          exact ⟨hlen, trivial⟩
  · cases items with
    | nil =>
      exact ⟨Nat.zero_le _, rfl⟩
    | cons oldest rest =>
      simp only [step, List.length_cons] at hlen ⊢
      exact ⟨by omega, trivial⟩

theorem step_push_full_rejected (cap : Nat) (items : List Nat) (v : Nat)
    (hfull : items.length = cap) :
    step cap items { kind := OpKind.push, value := v } =
      ( items
      , { kind := OpKind.push
          outcome := StepOutcome.rejectedFull
          hasValue := false
          value := 0
          len := cap } ) := by
  unfold step
  simp [hfull]

theorem step_pushOverwrite_full_evicts_oldest (cap : Nat) (oldest : Nat) (rest : List Nat) (v : Nat)
    (hcap : 0 < cap) (hfull : (oldest :: rest).length = cap) :
    step cap (oldest :: rest) { kind := OpKind.pushOverwrite, value := v } =
      ( rest ++ [v]
      , { kind := OpKind.pushOverwrite
          outcome := StepOutcome.overwritten
          hasValue := true
          value := oldest
          len := cap } ) := by
  unfold step
  have hne : (cap == 0) = false := beq_false_of_ne (Nat.ne_of_gt hcap)
  simp only [List.length_cons] at hfull
  simp [hne, hfull]

theorem step_pop_fifo (cap : Nat) (oldest : Nat) (rest : List Nat) (v : Nat) :
    step cap (oldest :: rest) { kind := OpKind.pop, value := v } =
      ( rest
      , { kind := OpKind.pop
          outcome := StepOutcome.popped
          hasValue := true
          value := oldest
          len := rest.length } ) := by
  rfl

private theorem runOps_bound_and_len (cap : Nat) (items : List Nat) (ops : List RingOp)
    (hlen : items.length ≤ cap) :
    (runOps cap items ops).1.length ≤ cap ∧
      (runOps cap items ops).2.length = ops.length ∧
      (∀ r ∈ (runOps cap items ops).2, r.len ≤ cap) := by
  induction ops generalizing items with
  | nil =>
    exact ⟨hlen, rfl, fun _ hr => by contradiction⟩
  | cons op rest ih =>
    have hstep := step_preserves_bound cap items op hlen
    have hrest := ih (step cap items op).1 hstep.1
    simp only [runOps]
    refine ⟨hrest.1, by simp [hrest.2.1], ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | htail
    · rw [hstep.2]
      exact hstep.1
    · exact hrest.2.2 r htail

theorem evaluate_len_le_capacity (input : SpecInput) :
    (evaluate input).finalLen = (evaluate input).finalItems.length ∧
      (evaluate input).finalLen ≤ input.capacity ∧
      (∀ r ∈ (evaluate input).steps, r.len ≤ input.capacity) := by
  have hrun := runOps_bound_and_len input.capacity [] input.ops (Nat.zero_le _)
  unfold evaluate
  dsimp only
  exact ⟨rfl, hrun.1, hrun.2.2⟩

private theorem extractValues_len_eq (target : StepOutcome) (recs : List StepRecord) :
    (extractValues target recs).length = countOutcome target recs := by
  induction recs with
  | nil => rfl
  | cons r rest ih =>
    unfold extractValues countOutcome
    cases h : r.outcome <;> cases target <;> simp [h, ih] <;> rfl

private theorem count_outcomes_sum (recs : List StepRecord) :
    countOutcome StepOutcome.pushed recs +
      countOutcome StepOutcome.overwritten recs +
      countOutcome StepOutcome.popped recs +
      countRejected recs = recs.length := by
  induction recs with
  | nil => rfl
  | cons r rest ih =>
    cases h : r.outcome <;>
      simp [countOutcome, countRejected, h] at ih ⊢ <;> omega

theorem evaluate_trace_accounting (input : SpecInput) :
    (evaluate input).steps.length = input.ops.length ∧
      (evaluate input).pushedCount + (evaluate input).overwrittenCount +
        (evaluate input).poppedCount + (evaluate input).rejectedCount = input.ops.length ∧
      (evaluate input).poppedValues.length = (evaluate input).poppedCount ∧
      (evaluate input).droppedValues.length = (evaluate input).overwrittenCount := by
  have hlen := (runOps_bound_and_len input.capacity [] input.ops (Nat.zero_le _)).2.1
  unfold evaluate
  dsimp only
  refine ⟨hlen, ?_, extractValues_len_eq _ _, extractValues_len_eq _ _⟩
  rw [count_outcomes_sum]
  exact hlen

end Specs.RingBuffer
