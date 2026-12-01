import Specs.Leb128

#print axioms Specs.Leb128.encode_nonempty
#print axioms Specs.Leb128.encode_bytes_le_255
#print axioms Specs.Leb128.encode_zero
#print axioms Specs.Leb128.encode_lt_128
#print axioms Specs.Leb128.encode_length_le_8
#print axioms Specs.Leb128.decode_empty
#print axioms Specs.Leb128.decode_overlong_two
#print axioms Specs.Leb128.decode_encode
#print axioms Specs.Leb128.decode_valid_bounded
#print axioms Specs.Leb128.decode_invalid_value_zero
#print axioms Specs.Leb128.evaluate_round_trip
#print axioms Specs.Leb128.evaluate_eq
