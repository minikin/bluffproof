use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::interval_merge::{Interval, SpecInput};

/// Returns valid boundary JSON payloads matching the Lean `decide` examples and edge cases.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"intervals":[{"start":10,"stop":15},{"start":2,"stop":5},{"start":4,"stop":4},{"start":9,"stop":3},{"start":5,"stop":8},{"start":12,"stop":14}]}"#,
        ),
        String::from(
            r#"{"intervals":[{"start":0,"stop":0},{"start":7,"stop":7},{"start":12,"stop":5}]}"#,
        ),
        String::from(
            r#"{"intervals":[{"start":9007199254740985,"stop":9007199254740991},{"start":0,"stop":9007199254740985}]}"#,
        ),
        String::from(
            r#"{"intervals":[{"start":3,"stop":7},{"start":3,"stop":5},{"start":8,"stop":9},{"start":1,"stop":2}]}"#,
        ),
        String::from(r#"{"intervals":[]}"#),
    ]
}

/// Returns invalid wire JSON payloads that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"intervals":[],"extra":1}"#),
        String::from(r#"{"intervals":[{"start":0,"stop":9007199254740992}]}"#),
        String::from(r#"{"intervals":[{"start":-1,"stop":5}]}"#),
        String::from(r#"{"intervals":[{"start":1.5,"stop":5}]}"#),
        String::from(r#"{"intervals":[{"start":1e1,"stop":20}]}"#),
        String::from(r#"{"intervals":[{"start":-0,"stop":5}]}"#),
        String::from(r#"{"intervals":[{"start":1,"stop":5,"extra":0}]}"#),
    ]
}

/// Deterministically maps arbitrary entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_entropy(entropy);
    let count = rng.next_bounded(18);
    let mut intervals = Vec::with_capacity(count);
    for _ in 0..count {
        let start = rng.next_safe_uint_cap(40);
        let stop = match rng.next_bounded(6) {
            0 => start,
            1 => rng.next_safe_uint_cap(40),
            _ => start.saturating_add(rng.next_u64() % 20).min(MAX_SAFE_INT),
        };
        intervals.push(Interval { start, stop });
    }
    let input = SpecInput { intervals };
    serde_json::to_string(&input).unwrap_or_else(|_| String::from(r#"{"intervals":[]}"#))
}
