import Specs.RaftVote

#print axioms Specs.RaftVote.step_term_monotonic
#print axioms Specs.RaftVote.step_log_unchanged
#print axioms Specs.RaftVote.step_stale_term_rejected
#print axioms Specs.RaftVote.step_higher_term_steps_down
#print axioms Specs.RaftVote.step_at_most_one_vote_same_term
#print axioms Specs.RaftVote.step_granted_implies_up_to_date_and_voted
#print axioms Specs.RaftVote.evaluate_at_most_one_candidate_per_term
#print axioms Specs.RaftVote.evaluate_trace_accounting
#print axioms Specs.RaftVote.evaluate_term_monotonic
