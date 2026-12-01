use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::semver::{BumpKind, SpecInput, Version};

/// Returns boundary and scenario JSON inputs matching the Lean `decide` traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"left":{"major":1,"minor":2,"patch":3},"right":{"major":1,"minor":5,"patch":0},"caretBase":{"major":1,"minor":2,"patch":0},"bumpKind":"major"}"#,
        ),
        String::from(
            r#"{"left":{"major":0,"minor":2,"patch":5},"right":{"major":0,"minor":2,"patch":3},"caretBase":{"major":0,"minor":2,"patch":0},"bumpKind":"minor"}"#,
        ),
        String::from(
            r#"{"left":{"major":0,"minor":0,"patch":3},"right":{"major":0,"minor":0,"patch":3},"caretBase":{"major":0,"minor":0,"patch":3},"bumpKind":"patch"}"#,
        ),
        String::from(
            r#"{"left":{"major":9007199254740991,"minor":4,"patch":7},"right":{"major":9007199254740991,"minor":4,"patch":8},"caretBase":{"major":9007199254740991,"minor":0,"patch":0},"bumpKind":"major"}"#,
        ),
        String::from(
            r#"{"left":{"major":0,"minor":0,"patch":0},"right":{"major":0,"minor":1,"patch":0},"caretBase":{"major":0,"minor":0,"patch":0},"bumpKind":"patch"}"#,
        ),
    ]
}

/// Returns invalid JSON inputs that must be rejected by strict wire validation.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"left":{"major":1,"minor":2,"patch":3,"extra":1},"right":{"major":1,"minor":5,"patch":0},"caretBase":{"major":1,"minor":2,"patch":0},"bumpKind":"major"}"#,
        ),
        String::from(
            r#"{"left":{"major":9007199254740992,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"minor"}"#,
        ),
        String::from(
            r#"{"left":{"major":-1,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"patch"}"#,
        ),
        String::from(
            r#"{"left":{"major":1.5,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"major"}"#,
        ),
        String::from(
            r#"{"left":{"major":1e1,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"major"}"#,
        ),
        String::from(
            r#"{"left":{"major":-0,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"major"}"#,
        ),
    ]
}

fn mix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn pick_component(word: u64) -> u64 {
    match word % 8 {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => MAX_SAFE_INT,
        4 => MAX_SAFE_INT - 1,
        5 => word % 20,
        6 => word % 1_000,
        _ => (word >> 11) & MAX_SAFE_INT,
    }
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut state = 0x5EED_085E_4E65_7200_u64 ^ (entropy.len() as u64);
    for &word in entropy {
        state ^= word;
        let _ = mix64(&mut state);
    }

    let left = Version {
        major: pick_component(mix64(&mut state)),
        minor: pick_component(mix64(&mut state)),
        patch: pick_component(mix64(&mut state)),
    };
    let right = Version {
        major: pick_component(mix64(&mut state)),
        minor: pick_component(mix64(&mut state)),
        patch: pick_component(mix64(&mut state)),
    };
    let caret_base = if mix64(&mut state).is_multiple_of(3) {
        Version {
            major: left.major,
            minor: if mix64(&mut state).is_multiple_of(2) {
                left.minor
            } else {
                0
            },
            patch: 0,
        }
    } else {
        Version {
            major: pick_component(mix64(&mut state)),
            minor: pick_component(mix64(&mut state)),
            patch: pick_component(mix64(&mut state)),
        }
    };
    let bump_kind = match mix64(&mut state) % 3 {
        0 => BumpKind::Major,
        1 => BumpKind::Minor,
        _ => BumpKind::Patch,
    };

    let input = SpecInput {
        left,
        right,
        caret_base,
        bump_kind,
    };
    serde_json::to_string(&input).unwrap_or_else(|_| {
        String::from(
            r#"{"left":{"major":0,"minor":0,"patch":0},"right":{"major":0,"minor":0,"patch":0},"caretBase":{"major":0,"minor":0,"patch":0},"bumpKind":"patch"}"#,
        )
    })
}
