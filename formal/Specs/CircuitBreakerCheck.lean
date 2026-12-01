import Specs.CircuitBreaker

#print axioms Specs.CircuitBreaker.initState_eq
#print axioms Specs.CircuitBreaker.advanceCooldown_before_timeout
#print axioms Specs.CircuitBreaker.advanceCooldown_at_timeout
#print axioms Specs.CircuitBreaker.step_open_blocked
#print axioms Specs.CircuitBreaker.step_closed_failure_trips
#print axioms Specs.CircuitBreaker.step_halfOpen_success_recovers
#print axioms Specs.CircuitBreaker.step_halfOpen_failure_trips
#print axioms Specs.CircuitBreaker.step_clock_monotonic
#print axioms Specs.CircuitBreaker.evaluate_clock_monotonic
#print axioms Specs.CircuitBreaker.evaluate_trace_accounting
#print axioms Specs.CircuitBreaker.evaluate_state_invariants
