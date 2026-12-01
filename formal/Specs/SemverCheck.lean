import Specs.Semver

#print axioms Specs.Semver.compareVersions_refl
#print axioms Specs.Semver.compareVersions_eq_iff
#print axioms Specs.Semver.compareVersions_lt_iff_gt
#print axioms Specs.Semver.compareVersions_trans_lt
#print axioms Specs.Semver.bumpVersion_bounded
#print axioms Specs.Semver.bumpVersion_strict_lt
#print axioms Specs.Semver.bumpVersion_major_eq
#print axioms Specs.Semver.bumpVersion_minor_eq
#print axioms Specs.Semver.bumpVersion_patch_eq
#print axioms Specs.Semver.matchesCaret_refl
#print axioms Specs.Semver.matchesCaret_zero_zero_iff
#print axioms Specs.Semver.matchesCaret_iff_bounds
#print axioms Specs.Semver.evaluate_eq
