import Lean.Data.Json
import Specs.OracleWire

namespace Specs.ShippingQuote

open Lean (FromJson Json ToJson)

-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)
inductive SpecInput_Zone_Enum where
  | «domestic»
  | «international»
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  weightGrams : Nat
  zone : SpecInput_Zone_Enum
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  accepted : Bool
  cents : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

-- END GENERATED TYPES

  /-- Cents for each started kilogram. -/
  def rate : SpecInput_Zone_Enum → Nat
    | .domestic => 100
    | .international => 250

  def evaluate (input : SpecInput) : SpecOutput :=
    if input.weightGrams ≤ 30000 then
      { accepted := true, cents := 400 + (input.weightGrams + 999) / 1000 * rate input.zone }
    else
      { accepted := false, cents := 0 }


-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)

def evalWireJson (j : Json) : Except String Json := do
    OracleWire.checkExactKeys "payload" ["weightGrams", "zone"] j
    let payload_weightGrams ← OracleWire.getObjField "payload" "weightGrams" j
    OracleWire.checkSafeNat "payload.weightGrams" (← Lean.fromJson? (α := Nat) payload_weightGrams)
    OracleWire.requireStrField "payload" "zone" j
    let input ← Lean.fromJson? (α := SpecInput) j
    let encoded := Lean.toJson (_root_.Specs.ShippingQuote.evaluate input)
    OracleWire.checkExactKeys "result" ["accepted", "cents"] encoded
    let result_cents ← OracleWire.getObjField "result" "cents" encoded
    OracleWire.checkSafeNat "result.cents" (← Lean.fromJson? (α := Nat) result_cents)
    pure encoded

-- END GENERATED WIRE
-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)
-- Scenario: Heaviest accepted parcel
example : evaluate ({ weightGrams := 30000, zone := SpecInput_Zone_Enum.«domestic» : SpecInput }) = { accepted := true, cents := 3400 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: One gram too heavy
example : evaluate ({ weightGrams := 30001, zone := SpecInput_Zone_Enum.«domestic» : SpecInput }) = { accepted := false, cents := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Domestic parcel of one gram over a kilogram
example : evaluate ({ weightGrams := 1001, zone := SpecInput_Zone_Enum.«domestic» : SpecInput }) = { accepted := true, cents := 600 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: International parcel of exactly one kilogram
example : evaluate ({ weightGrams := 1000, zone := SpecInput_Zone_Enum.«international» : SpecInput }) = { accepted := true, cents := 650 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Same price within a kilogram
example : evaluate ({ weightGrams := 1, zone := SpecInput_Zone_Enum.«domestic» : SpecInput }) = { accepted := true, cents := 500 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- END GENERATED EXAMPLES


-- Rule 1: Parcels over 30 kg are refused
theorem rule_1_parcels_over_30_kg_are_refused (input : SpecInput) :
    ((evaluate input).accepted = false ↔ 30000 < input.weightGrams) ∧
      (30000 < input.weightGrams → (evaluate input).cents = 0) := by
  unfold evaluate
  split <;> simp <;> omega

-- Rule 2: Each started kilogram costs the zone rate
theorem rule_2_each_started_kilogram_costs_the_zone_rate (input : SpecInput)
    (kilograms : Nat) (accepted : (evaluate input).accepted = true)
    (above : 1000 * kilograms < input.weightGrams + 1000)
    (within : input.weightGrams ≤ 1000 * kilograms) :
    (evaluate input).cents =
      400 + kilograms * (if input.zone = .domestic then 100 else 250) := by
  have started : (input.weightGrams + 999) / 1000 = kilograms := by omega
  unfold evaluate at *
  split at accepted
  · rename_i light
    cases zone : input.zone <;> simp [light, started, rate]
  · simp at accepted

-- Rule 3: A heavier parcel never costs less
theorem rule_3_a_heavier_parcel_never_costs_less (light heavy : SpecInput)
    (zone : light.zone = heavy.zone) (weight : light.weightGrams ≤ heavy.weightGrams)
    (accepted : (evaluate heavy).accepted = true) :
    (evaluate light).cents ≤ (evaluate heavy).cents := by
  unfold evaluate at *
  split at accepted
  · rename_i limit
    have lighter : light.weightGrams ≤ 30000 := Nat.le_trans weight limit
    simp only [limit, lighter, ite_true, zone]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · simp at accepted

end Specs.ShippingQuote
