import Specs.SnowflakeId

#print axioms Specs.SnowflakeId.initState_eq
#print axioms Specs.SnowflakeId.initState_bounds
#print axioms Specs.SnowflakeId.packId_le_maxSafeInt
#print axioms Specs.SnowflakeId.packId_decode
#print axioms Specs.SnowflakeId.packId_strict_mono
#print axioms Specs.SnowflakeId.step_skew_uses_nextMs
#print axioms Specs.SnowflakeId.step_rollover_advances_nextMs
#print axioms Specs.SnowflakeId.step_forward_resets_seq
#print axioms Specs.SnowflakeId.evaluate_ids_strictly_increasing
#print axioms Specs.SnowflakeId.evaluate_trace_accounting
