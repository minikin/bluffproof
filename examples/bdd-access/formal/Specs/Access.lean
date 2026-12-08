import Lean.Data.Json
import Specs.OracleWire

namespace Specs.Access

open Lean (FromJson Json ToJson)

-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)
inductive SpecInput_Mode_Enum where
  | «off»
  | «read»
  | «write»
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  confirmed : Bool
  mode : SpecInput_Mode_Enum
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  allowed : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

-- END GENERATED TYPES

  def evaluate (input : SpecInput) : SpecOutput :=
    { allowed :=
        match input.mode with
        | SpecInput_Mode_Enum.«read» => true
        | SpecInput_Mode_Enum.«write» => input.confirmed
        | SpecInput_Mode_Enum.«off» => false }


-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)

def evalWireJson (j : Json) : Except String Json := do
    OracleWire.checkExactKeys "payload" ["confirmed", "mode"] j
    OracleWire.requireStrField "payload" "mode" j
    let input ← Lean.fromJson? (α := SpecInput) j
    let encoded := Lean.toJson (_root_.Specs.Access.evaluate input)
    OracleWire.checkExactKeys "result" ["allowed"] encoded
    pure encoded

-- END GENERATED WIRE
-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)
-- Scenario: Read without confirmation
example : evaluate ({ confirmed := false, mode := SpecInput_Mode_Enum.«read» : SpecInput }) = { allowed := true : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl

-- Scenario: Off even when confirmed
example : evaluate ({ confirmed := true, mode := SpecInput_Mode_Enum.«off» : SpecInput }) = { allowed := false : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl

-- Scenario: Confirmed write
example : evaluate ({ confirmed := true, mode := SpecInput_Mode_Enum.«write» : SpecInput }) = { allowed := true : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl

-- Scenario: Unconfirmed write
example : evaluate ({ confirmed := false, mode := SpecInput_Mode_Enum.«write» : SpecInput }) = { allowed := false : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl

-- END GENERATED EXAMPLES


-- Rule 1: Read is allowed and off is refused
theorem rule_1_read_is_allowed_and_off_is_refused (input : SpecInput) :
    (input.mode = SpecInput_Mode_Enum.«read» → (evaluate input).allowed = true) ∧
      (input.mode = SpecInput_Mode_Enum.«off» → (evaluate input).allowed = false) := by
  cases h : input.mode <;> simp [evaluate, h]

-- Rule 2: Write requires confirmation
theorem rule_2_write_requires_confirmation (input : SpecInput)
    (h : input.mode = SpecInput_Mode_Enum.«write») :
    (evaluate input).allowed = input.confirmed := by
  cases hc : input.confirmed <;> simp [evaluate, h, hc]

end Specs.Access
