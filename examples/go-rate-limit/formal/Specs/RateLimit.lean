import Lean.Data.Json
import Specs.OracleWire

namespace Specs.RateLimit

open Lean (FromJson Json ToJson)

-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)
structure SpecInput where
  cost : Nat
  limit : Nat
  used : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  allowed : Bool
  rejected : Bool
  remaining : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

-- END GENERATED TYPES

  def evaluate (input : SpecInput) : SpecOutput :=
    let charged := input.used + input.cost
    if charged ≤ input.limit then
      { allowed := true, rejected := false, remaining := input.limit - charged }
    else
      { allowed := false, rejected := true, remaining := input.limit - input.used }

-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)

def evalWireJson (j : Json) : Except String Json := do
    OracleWire.checkExactKeys "payload" ["cost", "limit", "used"] j
    let payload_cost ← OracleWire.getObjField "payload" "cost" j
    OracleWire.checkSafeNat "payload.cost" (← Lean.fromJson? (α := Nat) payload_cost)
    let payload_limit ← OracleWire.getObjField "payload" "limit" j
    OracleWire.checkSafeNat "payload.limit" (← Lean.fromJson? (α := Nat) payload_limit)
    let payload_used ← OracleWire.getObjField "payload" "used" j
    OracleWire.checkSafeNat "payload.used" (← Lean.fromJson? (α := Nat) payload_used)
    let input ← Lean.fromJson? (α := SpecInput) j
    let encoded := Lean.toJson (_root_.Specs.RateLimit.evaluate input)
    OracleWire.checkExactKeys "result" ["allowed", "rejected", "remaining"] encoded
    let result_remaining ← OracleWire.getObjField "result" "remaining" encoded
    OracleWire.checkSafeNat "result.remaining" (← Lean.fromJson? (α := Nat) result_remaining)
    pure encoded

-- END GENERATED WIRE



-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)
-- Scenario: A request consumes the final token
example : evaluate ({ cost := 2, limit := 10, used := 8 : SpecInput }) = { allowed := true, rejected := false, remaining := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Decide requests at the capacity boundary
example : evaluate ({ cost := 0, limit := 0, used := 0 : SpecInput }) = { allowed := true, rejected := false, remaining := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Decide requests at the capacity boundary
example : evaluate ({ cost := 1, limit := 0, used := 0 : SpecInput }) = { allowed := false, rejected := true, remaining := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Decide requests at the capacity boundary
example : evaluate ({ cost := 1, limit := 9007199254740991, used := 9007199254740990 : SpecInput }) = { allowed := true, rejected := false, remaining := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Decide requests at the capacity boundary
example : evaluate ({ cost := 2, limit := 9007199254740991, used := 9007199254740990 : SpecInput }) = { allowed := false, rejected := true, remaining := 1 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: An accepted request leaves unused tokens
example : evaluate ({ cost := 2, limit := 10, used := 3 : SpecInput }) = { allowed := true, rejected := false, remaining := 5 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: A rejected request leaves the previous capacity intact
example : evaluate ({ cost := 3, limit := 10, used := 8 : SpecInput }) = { allowed := false, rejected := true, remaining := 2 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Usage above the limit has no available capacity
example : evaluate ({ cost := 0, limit := 1, used := 2 : SpecInput }) = { allowed := false, rejected := true, remaining := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- END GENERATED EXAMPLES


-- Rule 1: Allow requests within the limit
theorem rule_1_allow_requests_within_the_limit (input : SpecInput) :
    (evaluate input).allowed = true ↔ input.used + input.cost ≤ input.limit := by
  by_cases h : input.used + input.cost ≤ input.limit
  · simp [evaluate, h]
  · simp [evaluate, h]

-- Rule 2: Charge the cost of accepted requests
theorem rule_2_charge_the_cost_of_accepted_requests (input : SpecInput)
    (h : input.used + input.cost ≤ input.limit) :
    (evaluate input).rejected = false ∧
      (evaluate input).remaining + input.used + input.cost = input.limit := by
  simp [evaluate, h]
  omega

-- Rule 3: Preserve available capacity when a request is rejected
theorem rule_3_preserve_available_capacity_when_a_request_is_rejected (input : SpecInput)
    (h : input.limit < input.used + input.cost) :
    (evaluate input).rejected = true ∧
      (evaluate input).remaining = input.limit - input.used := by
  simp [evaluate, Nat.not_le.mpr h]


end Specs.RateLimit
