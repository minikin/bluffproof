import Specs.RingBuffer

#print axioms Specs.RingBuffer.evaluate_empty_ops
#print axioms Specs.RingBuffer.step_preserves_bound
#print axioms Specs.RingBuffer.step_push_full_rejected
#print axioms Specs.RingBuffer.step_pushOverwrite_full_evicts_oldest
#print axioms Specs.RingBuffer.step_pop_fifo
#print axioms Specs.RingBuffer.evaluate_len_le_capacity
#print axioms Specs.RingBuffer.evaluate_trace_accounting
