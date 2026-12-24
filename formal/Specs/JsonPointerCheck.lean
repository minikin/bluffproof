import Specs.JsonPointer

#print axioms Specs.JsonPointer.escapeToken_unescapeToken_roundtrip
#print axioms Specs.JsonPointer.formatPointer_parsePointer_roundtrip
#print axioms Specs.JsonPointer.evaluate_roundTripOk
#print axioms Specs.JsonPointer.parsePointer_empty
#print axioms Specs.JsonPointer.parsePointer_non_slash
#print axioms Specs.JsonPointer.unescapeToken_tilde_zero_one
#print axioms Specs.JsonPointer.evaluate_empty_pointer_root
#print axioms Specs.JsonPointer.evaluate_status_found_iff
#print axioms Specs.JsonPointer.lookupTokens_scalar_mismatch
#print axioms Specs.JsonPointer.evaluate_missing_root
#print axioms Specs.JsonPointer.evaluate_other_values_empty
#print axioms Specs.JsonPointer.evaluate_index_after_the_end
#print axioms Specs.JsonPointer.evaluate_found_value
