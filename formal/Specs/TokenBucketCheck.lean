import Specs.TokenBucket

#print axioms Specs.TokenBucket.initState_tokens_le_capacity
#print axioms Specs.TokenBucket.evaluate_tokens_le_capacity
#print axioms Specs.TokenBucket.step_clock_monotonic
#print axioms Specs.TokenBucket.step_duplicate_idempotent
#print axioms Specs.TokenBucket.step_zero_cost_allowed
#print axioms Specs.TokenBucket.step_denied_preserves_tokens_and_seen
#print axioms Specs.TokenBucket.step_allowed_exact_deduction
#print axioms Specs.TokenBucket.evaluate_trace_accounting
#print axioms Specs.TokenBucket.evaluate_seenIds_nodup_and_count
#print axioms Specs.TokenBucket.initState_eq
#print axioms Specs.TokenBucket.refill_skew
#print axioms Specs.TokenBucket.refill_forward
#print axioms Specs.TokenBucket.step_fresh_decision
#print axioms Specs.TokenBucket.evaluate_counts_eq
#print axioms Specs.TokenBucket.runSteps_cons
