//! `SemVer` 2.0.0 comparator, bounded bump, and caret range matcher matching `specs/08-semver.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "semver";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Version {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub major: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub minor: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub patch: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum VersionOrder {
    Lt,
    Eq,
    Gt,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BumpKind {
    Major,
    Minor,
    Patch,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub left: Version,
    pub right: Version,
    pub caret_base: Version,
    pub bump_kind: BumpKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub comparison: VersionOrder,
    pub bumped_left: Version,
    pub left_matches_caret: bool,
    pub right_matches_caret: bool,
    pub bumped_matches_caret: bool,
}

fn check_safe_version(ctx: &str, version: Version) -> Result<(), WireError> {
    for (field, value) in [
        ("major", version.major),
        ("minor", version.minor),
        ("patch", version.patch),
    ] {
        if value > MAX_SAFE_INT {
            return Err(WireError::Range(format!(
                "field '{ctx}.{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
            )));
        }
    }
    Ok(())
}

const fn sat_inc(n: u64) -> u64 {
    if n < MAX_SAFE_INT {
        n + 1
    } else {
        MAX_SAFE_INT
    }
}

#[must_use]
pub const fn compare_versions(left: Version, right: Version) -> VersionOrder {
    if left.major < right.major {
        VersionOrder::Lt
    } else if right.major < left.major {
        VersionOrder::Gt
    } else if left.minor < right.minor {
        VersionOrder::Lt
    } else if right.minor < left.minor {
        VersionOrder::Gt
    } else if left.patch < right.patch {
        VersionOrder::Lt
    } else if right.patch < left.patch {
        VersionOrder::Gt
    } else {
        VersionOrder::Eq
    }
}

#[must_use]
pub const fn bump_version(version: Version, kind: BumpKind) -> Version {
    match kind {
        BumpKind::Major => Version {
            major: sat_inc(version.major),
            minor: 0,
            patch: 0,
        },
        BumpKind::Minor => Version {
            major: version.major,
            minor: sat_inc(version.minor),
            patch: 0,
        },
        BumpKind::Patch => Version {
            major: version.major,
            minor: version.minor,
            patch: sat_inc(version.patch),
        },
    }
}

#[must_use]
pub const fn matches_caret(candidate: Version, base: Version) -> bool {
    if base.major > 0 {
        candidate.major == base.major
            && (candidate.minor > base.minor
                || (candidate.minor == base.minor && candidate.patch >= base.patch))
    } else if base.minor > 0 {
        candidate.major == 0 && candidate.minor == base.minor && candidate.patch >= base.patch
    } else {
        candidate.major == 0 && candidate.minor == 0 && candidate.patch == base.patch
    }
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    check_safe_version("left", input.left)?;
    check_safe_version("right", input.right)?;
    check_safe_version("caretBase", input.caret_base)?;

    let bumped_left = bump_version(input.left, input.bump_kind);
    Ok(SpecOutput {
        comparison: compare_versions(input.left, input.right),
        bumped_left,
        left_matches_caret: matches_caret(input.left, input.caret_base),
        right_matches_caret: matches_caret(input.right, input.caret_base),
        bumped_matches_caret: matches_caret(bumped_left, input.caret_base),
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
