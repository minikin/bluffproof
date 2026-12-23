-- Assumptions in a structure that some input meets.
structure WithinLimit (input : SpecInput) : Prop where
  some_amount : 0 < input.amount
  fits : input.amount ≤ input.limit
theorem structure_assumption (input : SpecInput) (h : WithinLimit input) :
    (evaluate input).flagged = false := by
  simp [evaluate, h.fits]

-- A value that carries its assumptions.
structure SmallOrder where
  input : SpecInput
  small : input.amount ≤ 20
  room : 20 ≤ input.limit
theorem carried_assumption (order : SmallOrder) : (evaluate order.input).outcome = .accepted := by
  have := order.small; have := order.room
  have : order.input.amount ≤ order.input.limit := by omega
  simp [evaluate, this]
theorem subtype_assumption (input : { i : SpecInput // i.amount ≤ i.limit }) :
    (evaluate input.val).outcome = .accepted := by
  simp [evaluate, input.property]

-- A class about the input, and not about the model.
class NoCoupon (input : SpecInput) : Prop where
  none : input.coupon = none
theorem class_assumption (input : SpecInput) [plain : NoCoupon input] (h : input.amount ≤ input.limit) :
    (evaluate input).total = input.amount := by
  simp [evaluate, h, couponValue, plain.none]

-- Some, and not all, values of an enum.
theorem two_of_three (input : SpecInput) (h : input.vip = false) :
    (evaluate input).outcome = .accepted ∨ (evaluate input).outcome = .refused := by
  unfold evaluate; split <;> simp [h]
theorem not_review (input : SpecInput) (h : 0 ≤ input.delta) : (evaluate input).outcome ≠ .review := by
  unfold evaluate; split
  · simp
  · split
    · simp_all; omega
    · simp
def isFinal (outcome : SpecOutput_Outcome_Enum) : Bool := match outcome with
  | .accepted | .refused => true
  | .review => false
theorem helper_match (input : SpecInput) (h : input.vip = false) : isFinal (evaluate input).outcome = true := by
  unfold evaluate; split <;> simp [h, isFinal]
theorem member_of_two (input : SpecInput) (h : input.vip = false) :
    (evaluate input).outcome ∈ [SpecOutput_Outcome_Enum.accepted, .refused] := by
  unfold evaluate; split <;> simp [h]
theorem all_tiers_but_one (input : SpecInput) (basic : input.tier ≠ .basic) (silver : input.tier ≠ .silver)
    (h : input.amount ≤ input.limit) : input.tier = .gold ∧ (evaluate input).flagged = false := by
  constructor
  · cases h : input.tier <;> simp_all
  · simp [evaluate, h]

-- Conditions that some input reaches.
theorem reachable_if (input : SpecInput) :
    if input.amount ≤ input.limit then (evaluate input).flagged = false else (evaluate input).flagged = true := by
  split
  · next h => simp [evaluate, h]
  · next h => unfold evaluate; split
              · contradiction
              · split <;> rfl
theorem one_sided_if (input : SpecInput) :
    if input.limit < input.amount then (evaluate input).flagged = true else True := by
  split
  · next h => unfold evaluate; split
              · omega
              · split <;> rfl
  · trivial
theorem exactly_when (input : SpecInput) :
    (evaluate input).flagged = true ↔ input.limit < input.amount := by
  unfold evaluate; split
  · simp; omega
  · split <;> simp <;> omega
theorem flag_as_text (input : SpecInput) :
    (evaluate input).flagged = decide (input.limit < input.amount) := by
  unfold evaluate; split
  · simp; omega
  · split <;> simp <;> omega

-- Two inputs.
theorem tier_changes_nothing (input : SpecInput) (tier : SpecInput_Tier_Enum) :
    evaluate { input with tier } = evaluate input := rfl
theorem frame (a b : SpecInput) (amount : a.amount = b.amount) (limit : a.limit = b.limit)
    (vip : a.vip = b.vip) (coupon : a.coupon = b.coupon) (delta : a.delta = b.delta) :
    evaluate a = evaluate b := by
  simp [evaluate, couponValue, amount, limit, vip, coupon, delta]
theorem larger_limit (a b : SpecInput) (same : a.amount = b.amount) (more : a.limit ≤ b.limit)
    (h : (evaluate a).outcome = .accepted) : (evaluate b).outcome = .accepted := by
  have : a.amount ≤ a.limit := by
    unfold evaluate at h; split at h
    · assumption
    · split at h <;> cases h
  have : b.amount ≤ b.limit := by omega
  simp [evaluate, this]

-- The result under a name.
theorem named_result (input : SpecInput) (out : SpecOutput) (h : evaluate input = out) : out.total ≤ input.amount := by
  subst h; unfold evaluate; split
  · simp
  · split <;> simp
theorem named_total (input : SpecInput) (total : Nat) (h : total = (evaluate input).total)
    (big : input.limit < input.amount) (vip : input.vip = false) : total = 0 := by
  subst h; simp [evaluate, vip, Nat.not_le.mpr big]
theorem some_result (input : SpecInput) : ∃ out, evaluate input = out ∧ out.total ≤ input.amount :=
  ⟨_, rfl, named_result input _ rfl⟩

-- What a result says about the input.
theorem back_to_the_input (input : SpecInput) (h : (evaluate input).outcome = .accepted) :
    input.amount ≤ input.limit := by
  unfold evaluate at h; split at h
  · assumption
  · split at h <;> cases h
theorem never_both (input : SpecInput) (accepted : (evaluate input).outcome = .accepted)
    (flagged : (evaluate input).flagged = true) : False := by
  unfold evaluate at accepted flagged; split at flagged
  · cases flagged
  · next h => simp [h] at accepted; split at accepted <;> cases accepted

-- Conclusions in parts: one that says nothing alone does no harm.
structure Refusal (input : SpecInput) (out : SpecOutput) : Prop where
  nothing_due : out.total = 0
  bounded : 0 ≤ out.total
  over : input.limit < input.amount
theorem structure_conclusion (input : SpecInput) (h : input.limit < input.amount) (vip : input.vip = false) :
    Refusal input (evaluate input) := by
  constructor <;> simp [evaluate, vip, Nat.not_le.mpr h, h]
theorem extra_part (input : SpecInput) : 0 ≤ (evaluate input).total ∧ (evaluate input).total ≤ input.amount :=
  ⟨Nat.zero_le _, named_result input _ rfl⟩
theorem without_inputs : (∀ input, (evaluate input).total ≤ input.amount) ∧
    ∀ input : SpecInput, input.amount = 0 → (evaluate input).outcome = .accepted :=
  ⟨fun input => named_result input _ rfl, fun input h => by simp [evaluate, h]⟩

-- Fixed fields, a list and arithmetic.
theorem fixed_fields (input : SpecInput) (h : input.amount = 0) (_ : input.coupon = some 3) :
    (evaluate input).total = 0 := by
  simp [evaluate, h]
theorem gold_nothing (input : SpecInput) (tier : input.tier = .gold) (h : input.amount ≤ discount input.tier)
    (limit : input.limit = 10) : (evaluate input).outcome = .accepted := by
  have : input.amount ≤ input.limit := by simp [tier, discount] at h; omega
  simp [evaluate, this]
theorem over_a_list (inputs : List SpecInput) (h : ∀ input ∈ inputs, input.amount ≤ input.limit) :
    ∀ input ∈ inputs, (evaluate input).flagged = false := by
  intro input member; simp [evaluate, h input member]
theorem mapped_list (inputs : List SpecInput) (h : ∀ input ∈ inputs, input.amount ≤ input.limit) :
    (inputs.map evaluate).all (fun out => !out.flagged) = true := by
  simp only [List.all_map, List.all_eq_true]; intro input member; simp [evaluate, h input member]
theorem checked_list (inputs : List SpecInput) :
    (inputs.all fun input => decide ((evaluate input).total ≤ input.amount)) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq]; exact fun input _ => named_result input _ rfl
theorem one_item (input : SpecInput) (item : SpecInput_Items_Item) (_ : item ∈ input.items)
    (h : input.amount = item.price * item.quantity) (limit : input.limit = item.quantity * item.price) :
    (evaluate input).outcome = .accepted := by
  simp [evaluate, h, limit, Nat.mul_comm]
theorem square (input : SpecInput) (h : input.amount * input.amount ≤ input.limit) :
    (evaluate input).outcome = .accepted := by
  have : input.amount ≤ input.limit := Nat.le_trans (Nat.le_mul_self _) h
  simp [evaluate, this]
theorem twice (input : SpecInput) (h : (evaluate input).outcome = .refused) :
    evaluate { input with amount := (evaluate input).total } = { outcome := .accepted, total := 0, flagged := false } := by
  unfold evaluate at h ⊢; split at h
  · cases h
  · split at h
    · cases h
    · next a b => simp [a, b]
