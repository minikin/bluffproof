def discount : SpecInput_Tier_Enum → Nat
  | .basic => 0
  | .silver => 5
  | .gold => 10

def couponValue (input : SpecInput) : Nat := input.coupon.getD 0

def evaluate (input : SpecInput) : SpecOutput :=
  if input.amount ≤ input.limit then
    { outcome := .accepted, total := input.amount - couponValue input, flagged := false }
  else if input.vip && decide (input.delta < 0) then
    { outcome := .review, total := input.amount, flagged := true }
  else { outcome := .refused, total := 0, flagged := true }

theorem rule_1_an_order_within_the_limit_is_accepted (input : SpecInput)
    (h : input.amount ≤ input.limit) : (evaluate input).outcome = .accepted := by
  simp [evaluate, h]

theorem rule_2_a_larger_order_is_not_accepted (input : SpecInput)
    (h : input.limit < input.amount) : (evaluate input).outcome ≠ .accepted := by
  unfold evaluate; split
  · omega
  · split <;> simp
