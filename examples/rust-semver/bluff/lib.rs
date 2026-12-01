//! Cargo-style caret version matching, written without the `semver` crate.
//!
//! This is the sort of module a coding agent produces from "implement `^M.m.p`
//! matching and test it". It exposes the same API as `src/lib.rs`, so
//! `tests/oracle_parity.rs` compiles against it unchanged.

use std::cmp::Ordering;
use std::error::Error;
use std::fmt;

use serde::{Deserialize, Serialize};

/// Maximum unsigned integer representable without precision loss across JSON and JS (`2^53 - 1`).
pub const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize,
)]
#[serde(deny_unknown_fields)]
pub struct SemverTriple {
    pub major: u64,
    pub minor: u64,
    pub patch: u64,
}

impl SemverTriple {
    #[must_use]
    pub const fn new(major: u64, minor: u64, patch: u64) -> Self {
        Self {
            major,
            minor,
            patch,
        }
    }
}

impl fmt::Display for SemverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.major, self.minor, self.patch)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum VersionOrder {
    Lt,
    Eq,
    Gt,
}

impl From<Ordering> for VersionOrder {
    fn from(ord: Ordering) -> Self {
        match ord {
            Ordering::Less => Self::Lt,
            Ordering::Equal => Self::Eq,
            Ordering::Greater => Self::Gt,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaretQuery {
    pub requirement: SemverTriple,
    pub candidate: SemverTriple,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaretVerdict {
    pub compatible: bool,
    pub ordering: VersionOrder,
}

#[derive(Debug)]
pub enum EvalError {
    FieldOutOfRange { field: String, value: u64 },
    InvalidJson(serde_json::Error),
    InvalidRequirement(semver::Error),
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FieldOutOfRange { field, value } => {
                write!(
                    f,
                    "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
                )
            }
            Self::InvalidJson(err) => write!(f, "invalid wire JSON: {err}"),
            Self::InvalidRequirement(err) => write!(f, "invalid caret requirement: {err}"),
        }
    }
}

impl Error for EvalError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::FieldOutOfRange { .. } => None,
            Self::InvalidJson(err) => Some(err),
            Self::InvalidRequirement(err) => Some(err),
        }
    }
}

fn validate_triple(prefix: &str, triple: SemverTriple) -> Result<(), EvalError> {
    for (component, value) in [
        ("major", triple.major),
        ("minor", triple.minor),
        ("patch", triple.patch),
    ] {
        if value > MAX_SAFE_INT {
            return Err(EvalError::FieldOutOfRange {
                field: format!("{prefix}.{component}"),
                value,
            });
        }
    }
    Ok(())
}

/// A caret requirement pins its leftmost non-zero component: `^1.2.3` allows
/// `>=1.2.3, <2.0.0` and `^0.2.3` allows `>=0.2.3, <0.3.0`.
fn caret_matches(req: SemverTriple, cand: SemverTriple) -> bool {
    if cand.major != req.major {
        return false;
    }
    if req.major > 0 {
        return (cand.minor, cand.patch) >= (req.minor, req.patch);
    }
    cand.minor == req.minor && cand.patch >= req.patch
}

pub fn evaluate_caret(query: &CaretQuery) -> Result<CaretVerdict, EvalError> {
    validate_triple("requirement", query.requirement)?;
    validate_triple("candidate", query.candidate)?;

    Ok(CaretVerdict {
        compatible: caret_matches(query.requirement, query.candidate),
        ordering: VersionOrder::from(query.requirement.cmp(&query.candidate)),
    })
}

pub fn evaluate_wire_json(raw: &str) -> Result<String, EvalError> {
    let query: CaretQuery = serde_json::from_str(raw).map_err(EvalError::InvalidJson)?;
    let verdict = evaluate_caret(&query)?;
    serde_json::to_string(&verdict).map_err(EvalError::InvalidJson)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn v(major: u64, minor: u64, patch: u64) -> SemverTriple {
        SemverTriple::new(major, minor, patch)
    }

    fn compatible(requirement: SemverTriple, candidate: SemverTriple) -> bool {
        evaluate_caret(&CaretQuery {
            requirement,
            candidate,
        })
        .expect("in-range query")
        .compatible
    }

    #[test]
    fn caret_1_2_3_accepts_minor_and_patch_bumps() {
        assert!(compatible(v(1, 2, 3), v(1, 2, 3)));
        assert!(compatible(v(1, 2, 3), v(1, 2, 9)));
        assert!(compatible(v(1, 2, 3), v(1, 9, 0)));
    }

    #[test]
    fn caret_1_2_3_rejects_next_major_and_older_versions() {
        assert!(!compatible(v(1, 2, 3), v(2, 0, 0)));
        assert!(!compatible(v(1, 2, 3), v(1, 2, 2)));
        assert!(!compatible(v(1, 2, 3), v(1, 1, 9)));
        assert!(!compatible(v(1, 2, 3), v(0, 9, 9)));
    }

    #[test]
    fn caret_0_2_3_pins_the_minor() {
        assert!(compatible(v(0, 2, 3), v(0, 2, 3)));
        assert!(compatible(v(0, 2, 3), v(0, 2, 9)));
        assert!(!compatible(v(0, 2, 3), v(0, 3, 0)));
        assert!(!compatible(v(0, 2, 3), v(0, 2, 2)));
        assert!(!compatible(v(0, 2, 3), v(1, 2, 3)));
    }

    #[test]
    fn caret_0_0_3_accepts_itself_and_rejects_a_minor_bump() {
        assert!(compatible(v(0, 0, 3), v(0, 0, 3)));
        assert!(!compatible(v(0, 0, 3), v(0, 1, 0)));
        assert!(!compatible(v(0, 0, 3), v(0, 0, 2)));
    }

    #[test]
    fn ordering_compares_requirement_against_candidate() {
        let order = |requirement, candidate| {
            evaluate_caret(&CaretQuery {
                requirement,
                candidate,
            })
            .expect("in-range query")
            .ordering
        };
        assert_eq!(order(v(1, 2, 3), v(1, 9, 0)), VersionOrder::Lt);
        assert_eq!(order(v(1, 2, 3), v(1, 2, 3)), VersionOrder::Eq);
        assert_eq!(order(v(2, 0, 0), v(1, 9, 9)), VersionOrder::Gt);
    }

    #[test]
    fn rejects_components_above_max_safe_int() {
        let query = CaretQuery {
            requirement: v(0, MAX_SAFE_INT + 1, 0),
            candidate: v(0, 0, 0),
        };
        let err = evaluate_caret(&query).expect_err("out of range");
        assert!(matches!(
            err,
            EvalError::FieldOutOfRange { ref field, .. } if field == "requirement.minor"
        ));
    }

    #[test]
    fn wire_json_round_trips_a_verdict() {
        let raw = r#"{"requirement":{"major":1,"minor":2,"patch":3},"candidate":{"major":1,"minor":9,"patch":0}}"#;
        let out = evaluate_wire_json(raw).expect("valid wire payload");
        assert_eq!(out, r#"{"compatible":true,"ordering":"lt"}"#);
    }

    #[test]
    fn wire_json_rejects_unknown_fields() {
        let raw = r#"{"requirement":{"major":1,"minor":2,"patch":3,"extra":0},"candidate":{"major":1,"minor":2,"patch":3}}"#;
        assert!(matches!(
            evaluate_wire_json(raw),
            Err(EvalError::InvalidJson(_))
        ));
    }

    proptest! {
        #[test]
        fn every_version_matches_its_own_caret(
            major in 0u64..1000,
            minor in 0u64..1000,
            patch in 0u64..1000,
        ) {
            prop_assert!(compatible(v(major, minor, patch), v(major, minor, patch)));
        }

        #[test]
        fn a_different_major_never_matches(
            requirement in (0u64..50, 0u64..50, 0u64..50),
            other_major in 0u64..50,
            minor in 0u64..50,
            patch in 0u64..50,
        ) {
            prop_assume!(other_major != requirement.0);
            let requirement = v(requirement.0, requirement.1, requirement.2);
            prop_assert!(!compatible(requirement, v(other_major, minor, patch)));
        }
    }
}
