import Lean.Data.Json
import Specs.OracleWire

namespace Specs.HttpByteRange

open Lean (FromJson Json ToJson)

inductive RangeKind where
  | bounds
  | suffix
  | «open»
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  entityLen : Nat
  kind : RangeKind
  start : Nat
  «end» : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive RangeStatus where
  | satisfiable
  | unsatisfiable
  deriving Repr, DecidableEq, FromJson, ToJson

inductive UnsatisfiableReason where
  | none
  | emptyEntity
  | invertedBounds
  | startOutOfRange
  | zeroSuffix
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  status : RangeStatus
  satisfiable : Bool
  reason : UnsatisfiableReason
  resolvedStart : Nat
  resolvedEnd : Nat
  byteLength : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def mkUnsatisfiable (reason : UnsatisfiableReason) : SpecOutput :=
  { status := RangeStatus.unsatisfiable
    satisfiable := false
    reason := reason
    resolvedStart := 0
    resolvedEnd := 0
    byteLength := 0 }

def mkSatisfiable (rStart rEnd : Nat) : SpecOutput :=
  { status := RangeStatus.satisfiable
    satisfiable := true
    reason := UnsatisfiableReason.none
    resolvedStart := rStart
    resolvedEnd := rEnd
    byteLength := rEnd - rStart + 1 }

def evaluate (input : SpecInput) : SpecOutput :=
  match input.kind with
  | RangeKind.bounds =>
      if input.«end» < input.start then
        mkUnsatisfiable UnsatisfiableReason.invertedBounds
      else if input.entityLen == 0 then
        mkUnsatisfiable UnsatisfiableReason.emptyEntity
      else if input.entityLen ≤ input.start then
        mkUnsatisfiable UnsatisfiableReason.startOutOfRange
      else
        mkSatisfiable input.start (Nat.min input.«end» (input.entityLen - 1))
  | RangeKind.suffix =>
      if input.«end» == 0 then
        mkUnsatisfiable UnsatisfiableReason.zeroSuffix
      else if input.entityLen == 0 then
        mkUnsatisfiable UnsatisfiableReason.emptyEntity
      else
        let rStart := if input.entityLen ≤ input.«end» then 0 else input.entityLen - input.«end»
        mkSatisfiable rStart (input.entityLen - 1)
  | RangeKind.«open» =>
      if input.entityLen == 0 then
        mkUnsatisfiable UnsatisfiableReason.emptyEntity
      else if input.entityLen ≤ input.start then
        mkUnsatisfiable UnsatisfiableReason.startOutOfRange
      else
        mkSatisfiable input.start (input.entityLen - 1)

private def checkSafeNatField (ctx : String) (field : String) (j : Json) : Except String Unit := do
  let val ← OracleWire.getObjField ctx field j
  let n ← val.getNat?
  OracleWire.checkSafeNat s!"{ctx}.{field}" n

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["entityLen", "kind", "start", "end"] j
  checkSafeNatField "payload" "entityLen" j
  OracleWire.requireStrField "payload" "kind" j
  let kindJson ← OracleWire.getObjField "payload" "kind" j
  let _ ← Lean.fromJson? (α := RangeKind) kindJson
  checkSafeNatField "payload" "start" j
  checkSafeNatField "payload" "end" j
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate { entityLen := 1000, kind := RangeKind.bounds, start := 500, «end» := 1500 } =
      { status := RangeStatus.satisfiable
        satisfiable := true
        reason := UnsatisfiableReason.none
        resolvedStart := 500
        resolvedEnd := 999
        byteLength := 500 } := by
  decide

example :
    evaluate { entityLen := 1000, kind := RangeKind.suffix, start := 77, «end» := 250 } =
      { status := RangeStatus.satisfiable
        satisfiable := true
        reason := UnsatisfiableReason.none
        resolvedStart := 750
        resolvedEnd := 999
        byteLength := 250 } := by
  decide

example :
    evaluate { entityLen := 50, kind := RangeKind.suffix, start := 0, «end» := 9007199254740991 } =
      { status := RangeStatus.satisfiable
        satisfiable := true
        reason := UnsatisfiableReason.none
        resolvedStart := 0
        resolvedEnd := 49
        byteLength := 50 } := by
  decide

example :
    evaluate
        { entityLen := 9007199254740991
          kind := RangeKind.«open»
          start := 9007199254740990
          «end» := 123 } =
      { status := RangeStatus.satisfiable
        satisfiable := true
        reason := UnsatisfiableReason.none
        resolvedStart := 9007199254740990
        resolvedEnd := 9007199254740990
        byteLength := 1 } := by
  decide

example :
    evaluate { entityLen := 10, kind := RangeKind.bounds, start := 8, «end» := 3 } =
      { status := RangeStatus.unsatisfiable
        satisfiable := false
        reason := UnsatisfiableReason.invertedBounds
        resolvedStart := 0
        resolvedEnd := 0
        byteLength := 0 } := by
  decide

example :
    evaluate { entityLen := 0, kind := RangeKind.«open», start := 0, «end» := 0 } =
      { status := RangeStatus.unsatisfiable
        satisfiable := false
        reason := UnsatisfiableReason.emptyEntity
        resolvedStart := 0
        resolvedEnd := 0
        byteLength := 0 } := by
  decide

theorem empty_entity_unsatisfiable (input : SpecInput) (h : input.entityLen = 0) :
    (evaluate input).satisfiable = false ∧
      (evaluate input).status = RangeStatus.unsatisfiable ∧
      (evaluate input).resolvedStart = 0 ∧
      (evaluate input).resolvedEnd = 0 ∧
      (evaluate input).byteLength = 0 := by
  cases hk : input.kind <;> simp only [evaluate, hk, h, beq_self_eq_true]
  · by_cases h1 : input.«end» < input.start <;> simp [h1, mkUnsatisfiable]
  · by_cases h1 : input.«end» == 0 <;> simp [h1, mkUnsatisfiable]
  · simp [mkUnsatisfiable]

theorem inverted_bounds_unsatisfiable (input : SpecInput)
    (hk : input.kind = RangeKind.bounds) (hlt : input.«end» < input.start) :
    (evaluate input) = mkUnsatisfiable UnsatisfiableReason.invertedBounds := by
  simp [evaluate, hk, hlt]

theorem zero_suffix_unsatisfiable (input : SpecInput)
    (hk : input.kind = RangeKind.suffix) (hz : input.«end» = 0) :
    (evaluate input) = mkUnsatisfiable UnsatisfiableReason.zeroSuffix := by
  simp [evaluate, hk, hz]

theorem bounds_branch_exact (input : SpecInput)
    (hk : input.kind = RangeKind.bounds)
    (hle : input.start ≤ input.«end»)
    (hlt : input.start < input.entityLen) :
    (evaluate input) =
      mkSatisfiable input.start (Nat.min input.«end» (input.entityLen - 1)) := by
  have hnotlt : ¬ input.«end» < input.start := Nat.not_lt_of_ge hle
  have hne : input.entityLen ≠ 0 := by omega
  have hnotle : ¬ input.entityLen ≤ input.start := Nat.not_le_of_gt hlt
  simp [evaluate, hk, hnotlt, hne, hnotle]

theorem suffix_branch_exact (input : SpecInput)
    (hk : input.kind = RangeKind.suffix)
    (hposEnd : 0 < input.«end»)
    (hposLen : 0 < input.entityLen) :
    (evaluate input).satisfiable = true ∧
      (evaluate input).resolvedEnd = input.entityLen - 1 ∧
      (evaluate input).byteLength = Nat.min input.«end» input.entityLen := by
  have hend : input.«end» ≠ 0 := Nat.ne_of_gt hposEnd
  have hlen : input.entityLen ≠ 0 := Nat.ne_of_gt hposLen
  simp only [evaluate, hk, hend, beq_iff_eq, ite_false, hlen, mkSatisfiable]
  by_cases hle : input.entityLen ≤ input.«end»
  · simp only [hle, ite_true, Nat.sub_zero, true_and, Nat.min]
    rw [Nat.min_eq_right hle]
    omega
  · have hlt : input.«end» ≤ input.entityLen := Nat.le_of_not_ge hle
    simp only [hle, ite_false, true_and, Nat.min]
    rw [Nat.min_eq_left hlt]
    omega

theorem open_branch_exact (input : SpecInput)
    (hk : input.kind = RangeKind.«open»)
    (hlt : input.start < input.entityLen) :
    (evaluate input) = mkSatisfiable input.start (input.entityLen - 1) := by
  have hne : input.entityLen ≠ 0 := by omega
  have hnotle : ¬ input.entityLen ≤ input.start := Nat.not_le_of_gt hlt
  simp [evaluate, hk, hne, hnotle]

theorem satisfiable_within_entity (input : SpecInput)
    (hsat : (evaluate input).satisfiable = true) :
    0 < input.entityLen ∧
      (evaluate input).resolvedStart ≤ (evaluate input).resolvedEnd ∧
      (evaluate input).resolvedEnd < input.entityLen ∧
      (evaluate input).byteLength =
        (evaluate input).resolvedEnd - (evaluate input).resolvedStart + 1 ∧
      1 ≤ (evaluate input).byteLength ∧
      (evaluate input).byteLength ≤ input.entityLen := by
  cases hk : input.kind <;> simp only [evaluate, hk] at hsat ⊢
  · by_cases h1 : input.«end» < input.start
    · simp [h1, mkUnsatisfiable] at hsat
    · by_cases h2 : input.entityLen = 0
      · simp [h1, h2, mkUnsatisfiable] at hsat
      · by_cases h3 : input.entityLen ≤ input.start
        · simp [h1, h2, h3, mkUnsatisfiable] at hsat
        · simp only [h1, h2, h3, beq_iff_eq, ite_false, mkSatisfiable, Nat.min] at hsat ⊢
          by_cases hmin : input.«end» ≤ input.entityLen - 1
          · rw [Nat.min_eq_left hmin]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
          · have hmin' : input.entityLen - 1 ≤ input.«end» := Nat.le_of_not_ge hmin
            rw [Nat.min_eq_right hmin']; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · by_cases h1 : input.«end» = 0
    · simp [h1, mkUnsatisfiable] at hsat
    · by_cases h2 : input.entityLen = 0
      · simp [h1, h2, mkUnsatisfiable] at hsat
      · simp only [h1, h2, beq_iff_eq, ite_false, mkSatisfiable] at hsat ⊢
        by_cases h3 : input.entityLen ≤ input.«end» <;> simp [h3] <;> omega
  · by_cases h2 : input.entityLen = 0
    · simp [h2, mkUnsatisfiable] at hsat
    · by_cases h3 : input.entityLen ≤ input.start
      · simp [h2, h3, mkUnsatisfiable] at hsat
      · simp only [h2, h3, beq_iff_eq, ite_false, mkSatisfiable] at hsat ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem unsatisfiable_zeroed (input : SpecInput)
    (hunsat : (evaluate input).satisfiable = false) :
    (evaluate input).status = RangeStatus.unsatisfiable ∧
      (evaluate input).resolvedStart = 0 ∧
      (evaluate input).resolvedEnd = 0 ∧
      (evaluate input).byteLength = 0 := by
  cases hk : input.kind <;> simp only [evaluate, hk] at hunsat ⊢
  · by_cases h1 : input.«end» < input.start
    · simp [h1, mkUnsatisfiable]
    · by_cases h2 : input.entityLen = 0
      · simp [h1, h2, mkUnsatisfiable]
      · by_cases h3 : input.entityLen ≤ input.start
        · simp [h1, h2, h3, mkUnsatisfiable]
        · simp [h1, h2, h3, mkSatisfiable] at hunsat
  · by_cases h1 : input.«end» = 0
    · simp [h1, mkUnsatisfiable]
    · by_cases h2 : input.entityLen = 0
      · simp [h1, h2, mkUnsatisfiable]
      · simp [h1, h2, mkSatisfiable] at hunsat
  · by_cases h2 : input.entityLen = 0
    · simp [h2, mkUnsatisfiable]
    · by_cases h3 : input.entityLen ≤ input.start
      · simp [h2, h3, mkUnsatisfiable]
      · simp [h2, h3, mkSatisfiable] at hunsat

theorem status_iff_satisfiable (input : SpecInput) :
    ((evaluate input).status = RangeStatus.satisfiable ↔ (evaluate input).satisfiable = true) ∧
      ((evaluate input).reason = UnsatisfiableReason.none ↔ (evaluate input).satisfiable = true) := by
  cases hk : input.kind <;> simp only [evaluate, hk]
  · by_cases h1 : input.«end» < input.start
    · simp [h1, mkUnsatisfiable]
    · by_cases h2 : input.entityLen = 0
      · simp [h1, h2, mkUnsatisfiable]
      · by_cases h3 : input.entityLen ≤ input.start
        · simp [h1, h2, h3, mkUnsatisfiable]
        · simp [h1, h2, h3, mkSatisfiable]
  · by_cases h1 : input.«end» = 0
    · simp [h1, mkUnsatisfiable]
    · by_cases h2 : input.entityLen = 0
      · simp [h1, h2, mkUnsatisfiable]
      · simp [h1, h2, mkSatisfiable]
  · by_cases h2 : input.entityLen = 0
    · simp [h2, mkUnsatisfiable]
    · by_cases h3 : input.entityLen ≤ input.start
      · simp [h2, h3, mkUnsatisfiable]
      · simp [h2, h3, mkSatisfiable]

theorem safe_int_outputs (input : SpecInput)
    (hlen : input.entityLen ≤ OracleWire.maxSafeInt) :
    (evaluate input).resolvedStart ≤ OracleWire.maxSafeInt ∧
      (evaluate input).resolvedEnd ≤ OracleWire.maxSafeInt ∧
      (evaluate input).byteLength ≤ OracleWire.maxSafeInt := by
  by_cases hsat : (evaluate input).satisfiable = true
  · have hbounds := satisfiable_within_entity input hsat
    omega
  · have hfalse : (evaluate input).satisfiable = false := Bool.eq_false_iff.mpr hsat
    have hz := unsatisfiable_zeroed input hfalse
    omega

/-- An empty entity is the reason of the refusal, unless the range itself is faulty. -/
theorem empty_entity_reason (input : SpecInput) (hlen : input.entityLen = 0)
    (hbounds : input.kind = RangeKind.bounds → input.start ≤ input.«end»)
    (hsuffix : input.kind = RangeKind.suffix → 0 < input.«end») :
    (evaluate input).reason = UnsatisfiableReason.emptyEntity := by
  cases hk : input.kind
  · have hnotlt : ¬ input.«end» < input.start := Nat.not_lt_of_ge (hbounds hk)
    simp [evaluate, hk, hnotlt, hlen, mkUnsatisfiable]
  · have hend : input.«end» ≠ 0 := Nat.ne_of_gt (hsuffix hk)
    simp [evaluate, hk, hend, hlen, mkUnsatisfiable]
  · simp [evaluate, hk, hlen, mkUnsatisfiable]

/-- A start after the last byte is the reason of the refusal when nothing else is wrong. -/
theorem start_out_of_range_reason (input : SpecInput) (hlen : 0 < input.entityLen)
    (hstart : input.entityLen ≤ input.start) (hkind : input.kind ≠ RangeKind.suffix)
    (hbounds : input.kind = RangeKind.bounds → input.start ≤ input.«end») :
    (evaluate input).reason = UnsatisfiableReason.startOutOfRange := by
  have hne : input.entityLen ≠ 0 := Nat.ne_of_gt hlen
  cases hk : input.kind
  · have hnotlt : ¬ input.«end» < input.start := Nat.not_lt_of_ge (hbounds hk)
    simp [evaluate, hk, hnotlt, hne, hstart, mkUnsatisfiable]
  · exact absurd hk hkind
  · simp [evaluate, hk, hne, hstart, mkUnsatisfiable]

end Specs.HttpByteRange
