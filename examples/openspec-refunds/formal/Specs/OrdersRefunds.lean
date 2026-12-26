import Lean.Data.Json
import Specs.OracleWire

namespace Specs.OrdersRefunds

open Lean (FromJson Json ToJson)

-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)
inductive SpecInput_Reason_Enum where
  | «changedMind»
  | «wrongSize»
  | «damaged»
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  daysSinceDelivery : Nat
  finalSale : Bool
  paidCents : Nat
  reason : SpecInput_Reason_Enum
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  refundCents : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

-- END GENERATED TYPES

  def evaluate (input : SpecInput) : SpecOutput :=
    if input.daysSinceDelivery ≤ 60 ∧ input.reason = .damaged then
      { refundCents := input.paidCents }
    else if input.finalSale then { refundCents := 0 }
    else if input.daysSinceDelivery ≤ 30 then { refundCents := input.paidCents }
    else if input.daysSinceDelivery ≤ 60 then { refundCents := input.paidCents * 50 / 100 }
    else { refundCents := 0 }


-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)

def evalWireJson (j : Json) : Except String Json := do
    OracleWire.checkExactKeys "payload" ["daysSinceDelivery", "finalSale", "paidCents", "reason"] j
    let payload_daysSinceDelivery ← OracleWire.getObjField "payload" "daysSinceDelivery" j
    OracleWire.checkSafeNat "payload.daysSinceDelivery" (← Lean.fromJson? (α := Nat) payload_daysSinceDelivery)
    let payload_paidCents ← OracleWire.getObjField "payload" "paidCents" j
    OracleWire.checkSafeNat "payload.paidCents" (← Lean.fromJson? (α := Nat) payload_paidCents)
    OracleWire.requireStrField "payload" "reason" j
    let input ← Lean.fromJson? (α := SpecInput) j
    let encoded := Lean.toJson (_root_.Specs.OrdersRefunds.evaluate input)
    OracleWire.checkExactKeys "result" ["refundCents"] encoded
    let result_refundCents ← OracleWire.getObjField "result" "refundCents" encoded
    OracleWire.checkSafeNat "result.refundCents" (← Lean.fromJson? (α := Nat) result_refundCents)
    pure encoded

-- END GENERATED WIRE
-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)
-- Scenario: Final-sale item returned the next day
example : evaluate ({ daysSinceDelivery := 1, finalSale := true, paidCents := 4999, reason := SpecInput_Reason_Enum.«wrongSize» : SpecInput }) = { refundCents := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Last day of the full refund
example : evaluate ({ daysSinceDelivery := 30, finalSale := false, paidCents := 4999, reason := SpecInput_Reason_Enum.«changedMind» : SpecInput }) = { refundCents := 4999 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: First day of the half refund
example : evaluate ({ daysSinceDelivery := 31, finalSale := false, paidCents := 4999, reason := SpecInput_Reason_Enum.«changedMind» : SpecInput }) = { refundCents := 2499 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Last day of the half refund
example : evaluate ({ daysSinceDelivery := 60, finalSale := false, paidCents := 5000, reason := SpecInput_Reason_Enum.«wrongSize» : SpecInput }) = { refundCents := 2500 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: One day too late
example : evaluate ({ daysSinceDelivery := 61, finalSale := false, paidCents := 4999, reason := SpecInput_Reason_Enum.«wrongSize» : SpecInput }) = { refundCents := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Free gift
example : evaluate ({ daysSinceDelivery := 0, finalSale := false, paidCents := 0, reason := SpecInput_Reason_Enum.«changedMind» : SpecInput }) = { refundCents := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Damaged final-sale item on the last day
example : evaluate ({ daysSinceDelivery := 60, finalSale := true, paidCents := 4999, reason := SpecInput_Reason_Enum.«damaged» : SpecInput }) = { refundCents := 4999 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Damaged item returned too late
example : evaluate ({ daysSinceDelivery := 61, finalSale := false, paidCents := 4999, reason := SpecInput_Reason_Enum.«damaged» : SpecInput }) = { refundCents := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- END GENERATED EXAMPLES


-- Rule 1: Final-sale items are not refunded
theorem rule_1_final_sale_items_are_not_refunded (input : SpecInput)
    (finalSale : input.finalSale = true) (undamaged : input.reason ≠ .damaged) :
    (evaluate input).refundCents = 0 := by
  grind [evaluate]

-- Rule 2: Full refund up to day 30
theorem rule_2_full_refund_up_to_day_30 (input : SpecInput)
    (regular : input.finalSale = false) (inTime : input.daysSinceDelivery ≤ 30) :
    (evaluate input).refundCents = input.paidCents := by
  grind [evaluate]

-- Rule 3: Half refund from day 31 to day 60
-- Half of the price, rounded down: twice the refund is the price, or one cent less.
theorem rule_3_half_refund_from_day_31_to_day_60 (input : SpecInput)
    (regular : input.finalSale = false) (undamaged : input.reason ≠ .damaged)
    (after30 : 31 ≤ input.daysSinceDelivery) (inTime : input.daysSinceDelivery ≤ 60) :
    2 * (evaluate input).refundCents ≤ input.paidCents ∧
      input.paidCents ≤ 2 * (evaluate input).refundCents + 1 := by
  grind [evaluate]

-- Rule 4: No refund after day 60
theorem rule_4_no_refund_after_day_60 (input : SpecInput)
    (late : 61 ≤ input.daysSinceDelivery) :
    (evaluate input).refundCents = 0 := by
  grind [evaluate]

-- Rule 5: A refund is never above the amount paid
theorem rule_5_a_refund_is_never_above_the_amount_paid (input : SpecInput) :
    (evaluate input).refundCents ≤ input.paidCents := by
  grind [evaluate]

-- Rule 6: Damaged items are refunded in full up to day 60
theorem rule_6_damaged_items_are_refunded_in_full_up_to_day_60 (input : SpecInput)
    (damaged : input.reason = .damaged) (inTime : input.daysSinceDelivery ≤ 60) :
    (evaluate input).refundCents = input.paidCents := by
  grind [evaluate]

end Specs.OrdersRefunds
