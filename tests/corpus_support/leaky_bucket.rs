use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::leaky_bucket::{Config, Op, SpecInput};

/// Canonical valid boundary JSON inputs matching the Lean `decide` examples and edge cases.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"capacity":10,"leakPerMs":3,"initialTimeMs":100},"ops":[{"id":1,"timestampMs":100,"amount":7},{"id":2,"timestampMs":102,"amount":5},{"id":3,"timestampMs":102,"amount":6},{"id":4,"timestampMs":95,"amount":3}]}"#,
        ),
        String::from(
            r#"{"config":{"capacity":0,"leakPerMs":9007199254740991,"initialTimeMs":10},"ops":[{"id":1,"timestampMs":9007199254740991,"amount":0},{"id":2,"timestampMs":9007199254740991,"amount":1}]}"#,
        ),
        String::from(
            r#"{"config":{"capacity":15,"leakPerMs":4,"initialTimeMs":50},"ops":[{"id":10,"timestampMs":51,"amount":11},{"id":11,"timestampMs":56,"amount":5},{"id":12,"timestampMs":58,"amount":16}]}"#,
        ),
        String::from(
            r#"{"config":{"capacity":0,"leakPerMs":0,"initialTimeMs":9007199254740991},"ops":[]}"#,
        ),
    ]
}

/// Canonical invalid wire JSON inputs covering range, token syntax, and schema checks.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"capacity":10,"leakPerMs":3,"initialTimeMs":100,"extra":1},"ops":[]}"#,
        ),
        String::from(
            r#"{"config":{"capacity":9007199254740992,"leakPerMs":3,"initialTimeMs":100},"ops":[]}"#,
        ),
        String::from(
            r#"{"config":{"capacity":10,"leakPerMs":3,"initialTimeMs":100},"ops":[{"id":1,"timestampMs":100,"amount":-1}]}"#,
        ),
        String::from(r#"{"config":{"capacity":10,"leakPerMs":1.5,"initialTimeMs":100},"ops":[]}"#),
        String::from(r#"{"config":{"capacity":10,"leakPerMs":1e1,"initialTimeMs":100},"ops":[]}"#),
        String::from(r#"{"config":{"capacity":10,"leakPerMs":-0,"initialTimeMs":100},"ops":[]}"#),
    ]
}

/// Deterministically maps arbitrary `u64` entropy words into a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_slice(entropy);
    let capacity = rng.next_safe_uint();
    let leak_per_ms = rng.next_safe_uint();
    let initial_time_ms = rng.next_safe_uint();

    let count = usize::try_from(rng.next_bounded_u64(24)).unwrap_or(0);
    let mut ops = Vec::with_capacity(count);
    let mut highest_ms = initial_time_ms;

    for idx in 0..count {
        let id = if rng.next_u64().is_multiple_of(4) {
            u64::try_from(idx).unwrap_or(0)
        } else {
            rng.next_safe_uint()
        };
        let timestamp_ms = match rng.next_u64() % 4 {
            0 => highest_ms,
            1 => {
                let delta = rng.next_bounded_u64(100).saturating_add(1);
                highest_ms = highest_ms.saturating_add(delta).min(MAX_SAFE_INT);
                highest_ms
            }
            2 => highest_ms.saturating_sub(rng.next_bounded_u64(100)),
            _ => {
                let ts = rng.next_safe_uint();
                highest_ms = highest_ms.max(ts);
                ts
            }
        };
        let near_cap = capacity.saturating_add(10).min(MAX_SAFE_INT);
        let amount = match rng.next_u64() % 5 {
            0 => 0,
            1 => capacity,
            2 | 3 => rng.next_bounded_u64(near_cap),
            _ => rng.next_safe_uint(),
        };
        ops.push(Op {
            id,
            timestamp_ms,
            amount,
        });
    }

    let input = SpecInput {
        config: Config {
            capacity,
            leak_per_ms,
            initial_time_ms,
        },
        ops,
    };
    serde_json::to_string(&input).unwrap_or_else(|_| {
        String::from(r#"{"config":{"capacity":0,"leakPerMs":0,"initialTimeMs":0},"ops":[]}"#)
    })
}
