import Specs.LeaseLock

#print axioms Specs.LeaseLock.initState_eq
#print axioms Specs.LeaseLock.step_clock_monotonic
#print axioms Specs.LeaseLock.step_fence_monotonic
#print axioms Specs.LeaseLock.step_acquire_strict_fence
#print axioms Specs.LeaseLock.step_acquire_while_held_rejected
#print axioms Specs.LeaseLock.step_renew_expired_rejected
#print axioms Specs.LeaseLock.step_renew_non_owner_rejected
#print axioms Specs.LeaseLock.step_renew_owner_preserves_fence
#print axioms Specs.LeaseLock.step_release_owner_frees
#print axioms Specs.LeaseLock.step_decision_matches_state
#print axioms Specs.LeaseLock.evaluate_trace_accounting
#print axioms Specs.LeaseLock.evaluate_fence_eq_acquiredCount
#print axioms Specs.LeaseLock.evaluate_free_canonical
#print axioms Specs.LeaseLock.evaluate_held_positive_window
