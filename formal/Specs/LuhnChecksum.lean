import Lean.Data.Json
import Specs.OracleWire

namespace Specs.LuhnChecksum

open Lean (FromJson Json ToJson)

inductive LuhnStatus where
  | ok
  | emptyInput
  | digitOutOfRange
  | checksumMismatch
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  payload : List Nat
  candidate : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  payloadStatus : LuhnStatus
  checkDigit : Nat
  withCheckDigit : List Nat
  withCheckDigitValid : Bool
  candidateStatus : LuhnStatus
  candidateValid : Bool
  candidateSumMod10 : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def allDigits (digits : List Nat) : Bool :=
  digits.all (fun d => decide (d ≤ 9))

def doubleDigit (d : Nat) : Nat :=
  let twice := 2 * d
  if twice > 9 then twice - 9 else twice

def luhnSumRev (doubleNext : Bool) : List Nat → Nat
  | [] => 0
  | d :: rest =>
      let w := if doubleNext then doubleDigit d else d
      w + luhnSumRev (!doubleNext) rest

def luhnSum (digits : List Nat) : Nat :=
  luhnSumRev false digits.reverse

def computeCheckDigit (payload : List Nat) : Nat :=
  let s := luhnSumRev true payload.reverse
  (10 - s % 10) % 10

def isValidLuhn (digits : List Nat) : Bool :=
  !digits.isEmpty && allDigits digits && (luhnSum digits % 10 == 0)

def evaluate (input : SpecInput) : SpecOutput :=
  let payloadOk := allDigits input.payload
  let (payloadStatus, checkDigit, withCheckDigit, withCheckDigitValid) :=
    if payloadOk then
      let cd := computeCheckDigit input.payload
      let full := input.payload ++ [cd]
      (LuhnStatus.ok, cd, full, isValidLuhn full)
    else
      (LuhnStatus.digitOutOfRange, 0, [], false)
  let (candidateStatus, candidateValid, candidateSumMod10) :=
    if input.candidate.isEmpty then
      (LuhnStatus.emptyInput, false, 0)
    else if !allDigits input.candidate then
      (LuhnStatus.digitOutOfRange, false, 0)
    else
      let rem := luhnSum input.candidate % 10
      if rem == 0 then
        (LuhnStatus.ok, true, 0)
      else
        (LuhnStatus.checksumMismatch, false, rem)
  { payloadStatus := payloadStatus
    checkDigit := checkDigit
    withCheckDigit := withCheckDigit
    withCheckDigitValid := withCheckDigitValid
    candidateStatus := candidateStatus
    candidateValid := candidateValid
    candidateSumMod10 := candidateSumMod10 }

private def checkSafeNatArr (ctx : String) (arrJson : Json) : Except String Unit := do
  let elems ← OracleWire.getArrElems ctx arrJson
  for (elem, idx) in elems.zipIdx do
    let n ← Lean.fromJson? (α := Nat) elem
    OracleWire.checkSafeNat s!"{ctx}[{idx}]" n

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["payload", "candidate"] j
  let payloadJson ← OracleWire.getObjField "payload" "payload" j
  checkSafeNatArr "payload" payloadJson
  let candidateJson ← OracleWire.getObjField "payload" "candidate" j
  checkSafeNatArr "candidate" candidateJson
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { payload := [7, 9, 9, 2, 7, 3, 9, 8, 7, 1]
        candidate := [7, 9, 9, 2, 7, 3, 9, 8, 7, 1, 3] } =
      { payloadStatus := LuhnStatus.ok
        checkDigit := 3
        withCheckDigit := [7, 9, 9, 2, 7, 3, 9, 8, 7, 1, 3]
        withCheckDigitValid := true
        candidateStatus := LuhnStatus.ok
        candidateValid := true
        candidateSumMod10 := 0 } := by
  decide

example :
    evaluate { payload := [], candidate := [] } =
      { payloadStatus := LuhnStatus.ok
        checkDigit := 0
        withCheckDigit := [0]
        withCheckDigitValid := true
        candidateStatus := LuhnStatus.emptyInput
        candidateValid := false
        candidateSumMod10 := 0 } := by
  decide

example :
    evaluate
      { payload := [4, 9, 9, 2, 7, 3, 9, 8, 7, 1]
        candidate := [4, 9, 9, 2, 7, 3, 9, 8, 7, 1, 7] } =
      { payloadStatus := LuhnStatus.ok
        checkDigit := 6
        withCheckDigit := [4, 9, 9, 2, 7, 3, 9, 8, 7, 1, 6]
        withCheckDigitValid := true
        candidateStatus := LuhnStatus.checksumMismatch
        candidateValid := false
        candidateSumMod10 := 1 } := by
  decide

example :
    evaluate
      { payload := [1, 10, 3]
        candidate := [9007199254740991] } =
      { payloadStatus := LuhnStatus.digitOutOfRange
        checkDigit := 0
        withCheckDigit := []
        withCheckDigitValid := false
        candidateStatus := LuhnStatus.digitOutOfRange
        candidateValid := false
        candidateSumMod10 := 0 } := by
  simp [evaluate, allDigits]

theorem computeCheckDigit_le_nine (payload : List Nat) :
    computeCheckDigit payload ≤ 9 := by
  unfold computeCheckDigit
  dsimp only
  omega

theorem doubleDigit_le_nine (d : Nat) (hd : d ≤ 9) :
    doubleDigit d ≤ 9 := by
  unfold doubleDigit
  dsimp only
  split <;> omega

theorem doubleDigit_inj_on_digits (a b : Nat) (ha : a ≤ 9) (hb : b ≤ 9)
    (heq : doubleDigit a = doubleDigit b) : a = b := by
  unfold doubleDigit at heq
  dsimp only at heq
  split at heq <;> split at heq <;> omega

private theorem allDigits_append (xs ys : List Nat) :
    allDigits (xs ++ ys) = (allDigits xs && allDigits ys) := by
  induction xs with
  | nil => simp [allDigits]
  | cons x rest ih =>
    simp only [allDigits, List.cons_append, List.all_cons] at ih ⊢
    rw [ih, Bool.and_assoc]

private theorem luhnSum_append_digit (payload : List Nat) (c : Nat) :
    luhnSum (payload ++ [c]) = c + luhnSumRev true payload.reverse := by
  unfold luhnSum
  rw [List.reverse_append]
  simp [luhnSumRev]

theorem computeCheckDigit_appended_valid (payload : List Nat)
    (hp : allDigits payload = true) :
    isValidLuhn (payload ++ [computeCheckDigit payload]) = true := by
  have hc : computeCheckDigit payload ≤ 9 := computeCheckDigit_le_nine payload
  have hall : allDigits (payload ++ [computeCheckDigit payload]) = true := by
    rw [allDigits_append, hp]
    simp [allDigits, hc]
  have hmod : luhnSum (payload ++ [computeCheckDigit payload]) % 10 = 0 := by
    rw [luhnSum_append_digit]
    unfold computeCheckDigit
    dsimp only
    omega
  unfold isValidLuhn
  simp [hall, hmod]

theorem computeCheckDigit_unique (payload : List Nat) (c : Nat)
    (hp : allDigits payload = true) (hc : c ≤ 9) :
    isValidLuhn (payload ++ [c]) = true ↔ c = computeCheckDigit payload := by
  constructor
  · intro hvalid
    unfold isValidLuhn at hvalid
    simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
    rw [luhnSum_append_digit] at hvalid
    unfold computeCheckDigit
    dsimp only
    omega
  · intro heq
    subst heq
    exact computeCheckDigit_appended_valid payload hp

theorem isValidLuhn_empty :
    isValidLuhn [] = false := by
  rfl

theorem isValidLuhn_out_of_range (digits : List Nat) (h : allDigits digits = false) :
    isValidLuhn digits = false := by
  simp [isValidLuhn, h]

theorem evaluate_payload_roundtrip (input : SpecInput)
    (hp : allDigits input.payload = true) :
    (evaluate input).payloadStatus = LuhnStatus.ok ∧
      (evaluate input).withCheckDigitValid = true ∧
      (evaluate input).checkDigit ≤ 9 := by
  unfold evaluate
  dsimp only
  simp [hp, computeCheckDigit_appended_valid input.payload hp, computeCheckDigit_le_nine input.payload]

theorem evaluate_candidate_parity (input : SpecInput) :
    (evaluate input).candidateValid = isValidLuhn input.candidate := by
  unfold evaluate isValidLuhn
  dsimp only
  by_cases hempty : input.candidate.isEmpty
  · simp [hempty]
  · by_cases hdigits : allDigits input.candidate
    · simp only [hempty, Bool.not_false, hdigits, Bool.true_and, Bool.not_true]
      by_cases hmod : luhnSum input.candidate % 10 == 0
      · simp [hmod]
      · simp [hmod]
    · simp [hempty, hdigits]

end Specs.LuhnChecksum
