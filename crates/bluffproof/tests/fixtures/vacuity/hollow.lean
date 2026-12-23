-- Assumptions that exclude each other.
structure Eligible (input : SpecInput) : Prop where
  large : 50 < input.amount
  small : input.amount < 20
def EligibleText (input : SpecInput) : Prop := 50 < input.amount ∧ input.amount < 20
structure EligibleOrder where
  input : SpecInput
  large : 50 < input.amount
  small : input.amount < 20
structure Wrapped where
  name : String
  order : EligibleOrder
class NoTier (input : SpecInput) : Prop where
  basic : input.tier ≠ .basic
  silver : input.tier ≠ .silver
  gold : input.tier ≠ .gold
theorem impossible_structure (input : SpecInput) (h : Eligible input) : (evaluate input).outcome = .accepted := by --! contradictory hypothesis: `Eligible input` can never hold
  have := h.large; have := h.small; omega
theorem impossible_structure_unfolded (input : SpecInput) (h : Eligible input) : (evaluate input).outcome = .accepted := by --! contradictory hypothesis: `Eligible input` can never hold
  obtain ⟨large, small⟩ := h; unfold evaluate; split <;> (try split) <;> first | rfl | omega
theorem impossible_definition (input : SpecInput) (h : EligibleText input) : (evaluate input).total = 5 := by --! contradictory hypothesis: `EligibleText input` can never hold
  unfold EligibleText at h; omega
theorem impossible_value (order : EligibleOrder) : (evaluate order.input).total = 5 := by --! contradictory hypothesis: `EligibleOrder` has no value
  have := order.large; have := order.small; omega
theorem impossible_nested (order : Wrapped) : (evaluate order.order.input).total = 5 := by --! contradictory hypothesis: `Wrapped` has no value
  have := order.order.large; have := order.order.small; omega
theorem impossible_subtype (input : { i : SpecInput // 50 < i.amount ∧ i.amount < 20 }) : (evaluate input.val).total = 5 := by --! contradictory hypothesis
  have := input.property; omega
theorem impossible_class (input : SpecInput) [no : NoTier input] : (evaluate input).total = 5 := by --! contradictory hypothesis: `NoTier input` can never hold
  cases h : input.tier
  · exact absurd h no.basic
  · exact absurd h no.silver
  · exact absurd h no.gold
theorem impossible_enum (input : SpecInput) (basic : input.tier ≠ .basic) (silver : input.tier ≠ .silver) --! contradictory hypothesis
    (gold : input.tier ≠ .gold) : (evaluate input).total = 5 := by
  cases h : input.tier <;> simp_all
theorem impossible_neither (input : SpecInput) (h : ¬ (input.tier = .basic ∨ input.tier = .silver ∨ input.tier = .gold)) : --! contradictory hypothesis
    (evaluate input).total = 5 := by
  cases h : input.tier <;> simp_all
theorem impossible_bool (input : SpecInput) (yes : input.vip ≠ true) (no : input.vip ≠ false) : (evaluate input).total = 5 := by --! contradictory hypothesis
  cases h : input.vip <;> simp_all

-- A conclusion that lists every value.
def isKnown (outcome : SpecOutput_Outcome_Enum) : Prop := outcome = .accepted ∨ outcome = .refused ∨ outcome = .review
def statusOk (out : SpecOutput) : Bool := match out.outcome with
  | .accepted => true
  | .refused => true
  | .review => true
theorem every_value (input : SpecInput) : --! tautological conclusion
    (evaluate input).outcome = .accepted ∨ (evaluate input).outcome = .refused ∨ (evaluate input).outcome = .review := by
  cases (evaluate input).outcome <;> simp
theorem every_value_unfolded (input : SpecInput) : --! tautological conclusion
    (evaluate input).outcome = .accepted ∨ (evaluate input).outcome = .refused ∨ (evaluate input).outcome = .review := by
  unfold evaluate; split <;> (try split) <;> simp
theorem every_value_member (input : SpecInput) : --! tautological conclusion
    (evaluate input).outcome ∈ [SpecOutput_Outcome_Enum.accepted, .refused, .review] := by
  unfold evaluate; split <;> (try split) <;> simp
theorem every_value_helper (input : SpecInput) : isKnown (evaluate input).outcome := by --! tautological conclusion: `isKnown (evaluate input).outcome` holds for any model
  unfold evaluate isKnown; split <;> (try split) <;> simp
theorem every_value_bool (input : SpecInput) : statusOk (evaluate input) = true := by --! tautological conclusion: `statusOk (evaluate input) = true` holds for any model
  unfold evaluate; split <;> (try split) <;> rfl
theorem every_value_match (input : SpecInput) : --! tautological conclusion
    (match (evaluate input).outcome with | .accepted => True | .refused => True | .review => True) := by
  split <;> trivial
theorem every_other_value (input : SpecInput) (h : (evaluate input).outcome ≠ .accepted) : --! tautological conclusion
    (evaluate input).outcome = .refused ∨ (evaluate input).outcome = .review := by
  cases h2 : (evaluate input).outcome <;> simp_all
def rank : SpecOutput_Outcome_Enum → Nat
  | .accepted => 0
  | .refused => 1
  | .review => 2
theorem every_value_ranked (input : SpecInput) : rank (evaluate input).outcome < 3 := by --! tautological conclusion
  unfold evaluate; split <;> (try split) <;> simp [rank]
theorem not_two_values (input : SpecInput) : --! tautological conclusion
    ¬ ((evaluate input).outcome = .accepted ∧ (evaluate input).outcome = .refused) := by
  rintro ⟨one, other⟩; rw [one] at other; cases other

-- A conclusion in a structure without content.
structure Checked (out : SpecOutput) : Prop where
  bounded : 0 ≤ out.total
inductive Seen (out : SpecOutput) : Prop where
  | mk
inductive Handled (out : SpecOutput) : Prop where
  | none (h : out.total = 0)
  | some (h : 0 < out.total)
theorem empty_structure (input : SpecInput) : Checked (evaluate input) := ⟨Nat.zero_le _⟩ --! tautological conclusion
theorem empty_inductive (input : SpecInput) : Seen (evaluate input) := .mk --! tautological conclusion
def ignored (_ : SpecOutput) (n : Nat) : Prop := n = 3 → n * n = 9
theorem empty_definition (input : SpecInput) : ignored (evaluate input) input.amount := by --! tautological conclusion: `ignored (evaluate input) input.amount` does not depend on `evaluate`
  intro h; rw [h]
theorem empty_choice (input : SpecInput) : Handled (evaluate input) := --! tautological conclusion
  (Nat.eq_zero_or_pos _).elim .none .some

-- The same input, or the model under another name.
def expected (input : SpecInput) : SpecOutput := evaluate input
theorem same_input (a b : SpecInput) (h : a = b) : evaluate a = evaluate b := by rw [h] --! tautological conclusion: `evaluate a = evaluate b` holds for any model
theorem same_fields (a b : SpecInput) (amount : a.amount = b.amount) (limit : a.limit = b.limit) (_ : a.tier = b.tier) --! tautological conclusion
    (vip : a.vip = b.vip) (coupon : a.coupon = b.coupon) (delta : a.delta = b.delta) (_ : a.items = b.items) :
    evaluate a = evaluate b := by
  unfold evaluate couponValue; rw [amount, limit, vip, coupon, delta]
theorem every_equal_input (input : SpecInput) : ∀ other, other = input → evaluate other = evaluate input := by --! tautological conclusion
  intro other h; rw [h]
theorem different_results (a b : SpecInput) (h : evaluate a ≠ evaluate b) : a ≠ b := by --! tautological conclusion: `a ≠ b` holds for any model
  intro same; exact h (by rw [same])
theorem other_name (input : SpecInput) : evaluate input = expected input := rfl --! tautological conclusion: `evaluate input = expected input` holds for any model

-- The rule as an assumption.
structure Laws : Prop where
  review : ∀ i : SpecInput, i.limit < i.amount → i.vip = true → (evaluate i).outcome = .review
class HasLaws : Prop where
  review : ∀ i : SpecInput, i.limit < i.amount → i.vip = true → (evaluate i).outcome = .review
structure Policy where
  most : Nat
  holds : ∀ input, (evaluate input).total ≤ most
theorem assumed_field (policy : Policy) (input : SpecInput) : (evaluate input).total ≤ policy.most + 1 := by --! follows from the assumption
  have := policy.holds input; omega
theorem assumed (law : ∀ i : SpecInput, i.limit < i.amount → (evaluate i).total = 7) (input : SpecInput) --! follows from the assumption
    (h : input.limit < input.amount) : (evaluate input).total < 9 := by
  have := law input h; omega
theorem assumed_structure (laws : Laws) (input : SpecInput) (h : input.limit < input.amount) (vip : input.vip = true) : --! follows from the assumption
    (evaluate input).outcome = .review := laws.review input h vip
theorem assumed_class [laws : HasLaws] (input : SpecInput) (h : input.limit < input.amount) (vip : input.vip = true) : --! follows from the assumption
    (evaluate input).outcome = .review := laws.review input h vip

-- A fact about a helper with a mention of the model.
def classify (n : Nat) : SpecOutput_Outcome_Enum := if n * n ≤ 100 then .accepted else .refused
theorem helper_and_mention (input : SpecInput) (h : input.amount ≤ 10) : --! `classify input.amount = SpecOutput_Outcome_Enum.accepted` is not about `evaluate`; `(evaluate input).total ≥ 0` holds for any model
    classify input.amount = .accepted ∧ (evaluate input).total ≥ 0 := by
  have : input.amount * input.amount ≤ 10 * 10 := Nat.mul_le_mul h h
  constructor
  · simp [classify]; omega
  · simp [evaluate]
theorem unused_result (input : SpecInput) (out : SpecOutput) (_ : evaluate input = out) (h : input.amount ≤ 10) : --! missing model reference
    classify input.amount = .accepted := by
  have : input.amount * input.amount ≤ 10 * 10 := Nat.mul_le_mul h h
  simp [classify]; omega
theorem unused_assumption (input : SpecInput) (_ : (evaluate input).total ≤ 10) (h : input.amount ≤ 10) : --! its proof never uses what `evaluate` does
    classify input.amount = .accepted := by
  have : input.amount * input.amount ≤ 10 * 10 := Nat.mul_le_mul h h
  simp [classify]; omega

-- Conditions no input reaches, and arithmetic.
theorem never_reached (input : SpecInput) : --! tautological conclusion
    if 50 < input.amount ∧ input.amount < 20 then (evaluate input).outcome = .accepted else True := by
  split
  · omega
  · trivial
theorem negative_square (input : SpecInput) (h : input.delta * input.delta < 0) : (evaluate input).total = 5 := by --! contradictory hypothesis: `input.delta * input.delta < 0` can never hold
  have := Int.sq_nonneg input.delta; grind
theorem either_order (input : SpecInput) : --! tautological conclusion
    (evaluate input).total * input.amount = input.amount * (evaluate input).total := Nat.mul_comm _ _
theorem some_bound (input : SpecInput) : ∃ bound, (evaluate input).total ≤ bound := --! tautological conclusion
  ⟨input.amount, by unfold evaluate; split <;> (try split) <;> simp⟩

-- One input.
theorem one_input (input : SpecInput) --! missing universal input parameter
    (h : input = { amount := 1, limit := 2, tier := .gold, vip := false, coupon := none, delta := 0, items := [] }) :
    (evaluate input).outcome = .accepted := by
  subst h; decide
structure Fixed (input : SpecInput) : Prop where
  value : input = { amount := 1, limit := 2, tier := .gold, vip := false, coupon := none, delta := 0, items := [] }
theorem one_input_structure (input : SpecInput) (h : Fixed input) : (evaluate input).outcome = .accepted := by --! missing universal input parameter
  rw [h.value]; decide
theorem two_inputs (input : SpecInput) --! missing universal input parameter
    (h : input = { amount := 1, limit := 2, tier := .gold, vip := false, coupon := none, delta := 0, items := [] } ∨
      { amount := 2, limit := 2, tier := .gold, vip := false, coupon := none, delta := 0, items := [] } = input) :
    (evaluate input).outcome = .accepted := by
  rcases h with h | h <;> subst h <;> decide
theorem listed_inputs : --! missing universal input parameter
    ([{ amount := 1, limit := 2, tier := .gold, vip := false, coupon := none, delta := 0, items := [] }].all
      fun input => (evaluate input).total == 1) = true := by decide
