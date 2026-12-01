import Specs.Utf8Validator

#print axioms Specs.Utf8Validator.empty_valid
#print axioms Specs.Utf8Validator.ascii_valid
#print axioms Specs.Utf8Validator.evaluate_valid_iff_status
#print axioms Specs.Utf8Validator.evaluate_invalid_clears_codepoints
#print axioms Specs.Utf8Validator.evaluate_valid_consumedBytes
#print axioms Specs.Utf8Validator.evaluate_codepoints_scalar
#print axioms Specs.Utf8Validator.evaluate_codepoints_safe
#print axioms Specs.Utf8Validator.decode_overlong_2byte
#print axioms Specs.Utf8Validator.decode_surrogate
#print axioms Specs.Utf8Validator.decode_unexpected_continuation
#print axioms Specs.Utf8Validator.decode_encodeScalar_round_trip
