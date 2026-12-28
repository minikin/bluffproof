import Specs.Ipv4Cidr

#print axioms Specs.Ipv4Cidr.toU32_lt_pow32
#print axioms Specs.Ipv4Cidr.fromU32_toU32
#print axioms Specs.Ipv4Cidr.validateCidr_prefix_gt_32
#print axioms Specs.Ipv4Cidr.validateCidr_nonzero_host
#print axioms Specs.Ipv4Cidr.evaluate_valid_range
#print axioms Specs.Ipv4Cidr.evaluate_contains_network_addr
#print axioms Specs.Ipv4Cidr.evaluate_slash32_contains_iff
#print axioms Specs.Ipv4Cidr.evaluate_overlaps_symmetric
#print axioms Specs.Ipv4Cidr.evaluate_overlaps_refl
#print axioms Specs.Ipv4Cidr.evaluate_probe_valid_iff
#print axioms Specs.Ipv4Cidr.evaluate_containsProbe_iff
#print axioms Specs.Ipv4Cidr.evaluate_containsProbe_invalid_probe
#print axioms Specs.Ipv4Cidr.evaluate_overlapsOther_iff
#print axioms Specs.Ipv4Cidr.evaluate_invalid_primary
