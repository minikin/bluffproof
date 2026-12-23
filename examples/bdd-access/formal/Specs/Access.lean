import Lean.Data.Json
import Specs.OracleWire

namespace Specs.Access

open Lean (FromJson Json ToJson)

-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)
inductive SpecInput_Scope_Enum where
  | «read»
  | «write»
  | «admin»
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  confirmed : Bool
  scope : SpecInput_Scope_Enum
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  issued : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

-- END GENERATED TYPES

  def evaluate (input : SpecInput) : SpecOutput :=
    { issued :=
        match input.scope with
        | SpecInput_Scope_Enum.«read» => true
        | SpecInput_Scope_Enum.«write» => input.confirmed
        | SpecInput_Scope_Enum.«admin» => false }


-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)

def evalWireJson (j : Json) : Except String Json := do
    OracleWire.checkExactKeys "payload" ["confirmed", "scope"] j
    OracleWire.requireStrField "payload" "scope" j
    let input ← Lean.fromJson? (α := SpecInput) j
    let encoded := Lean.toJson (_root_.Specs.Access.evaluate input)
    OracleWire.checkExactKeys "result" ["issued"] encoded
    pure encoded

-- END GENERATED WIRE
-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)
-- Scenario: Read token without confirmation
example : evaluate ({ confirmed := false, scope := SpecInput_Scope_Enum.«read» : SpecInput }) = { issued := true : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Admin token even when confirmed
example : evaluate ({ confirmed := true, scope := SpecInput_Scope_Enum.«admin» : SpecInput }) = { issued := false : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Confirmed write token
example : evaluate ({ confirmed := true, scope := SpecInput_Scope_Enum.«write» : SpecInput }) = { issued := true : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Unconfirmed write token
example : evaluate ({ confirmed := false, scope := SpecInput_Scope_Enum.«write» : SpecInput }) = { issued := false : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- END GENERATED EXAMPLES


-- Rule 1: A read token is issued and an admin token is refused
theorem rule_1_a_read_token_is_issued_and_an_admin_token_is_refused (input : SpecInput) :
    (input.scope = SpecInput_Scope_Enum.«read» → (evaluate input).issued = true) ∧
      (input.scope = SpecInput_Scope_Enum.«admin» → (evaluate input).issued = false) := by
  cases h : input.scope <;> simp [evaluate, h]

-- Rule 2: A write token requires confirmation
theorem rule_2_a_write_token_requires_confirmation (input : SpecInput)
    (h : input.scope = SpecInput_Scope_Enum.«write») :
    (evaluate input).issued = input.confirmed := by
  cases hc : input.confirmed <;> simp [evaluate, h, hc]

end Specs.Access
