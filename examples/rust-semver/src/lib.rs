//! Cargo `SemVer` caret compatibility and ordering checked against the `semver` crate.

use std::cmp::Ordering;
use std::error::Error;
use std::fmt;

use semver::{Version, VersionReq};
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
            Self::InvalidJson(err) => {
                write!(f, "invalid wire JSON: {err}")
            }
            Self::InvalidRequirement(err) => {
                write!(f, "invalid caret requirement: {err}")
            }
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

pub fn evaluate_caret(query: &CaretQuery) -> Result<CaretVerdict, EvalError> {
    validate_triple("requirement", query.requirement)?;
    validate_triple("candidate", query.candidate)?;

    let req_text = format!(
        "^{}.{}.{}",
        query.requirement.major, query.requirement.minor, query.requirement.patch
    );
    let req = VersionReq::parse(&req_text).map_err(EvalError::InvalidRequirement)?;
    let req_ver = Version::new(
        query.requirement.major,
        query.requirement.minor,
        query.requirement.patch,
    );
    let cand_ver = Version::new(
        query.candidate.major,
        query.candidate.minor,
        query.candidate.patch,
    );

    Ok(CaretVerdict {
        compatible: req.matches(&cand_ver),
        ordering: VersionOrder::from(req_ver.cmp(&cand_ver)),
    })
}

pub fn evaluate_wire_json(raw: &str) -> Result<String, EvalError> {
    let query: CaretQuery = serde_json::from_str(raw).map_err(EvalError::InvalidJson)?;
    let verdict = evaluate_caret(&query)?;
    serde_json::to_string(&verdict).map_err(EvalError::InvalidJson)
}
