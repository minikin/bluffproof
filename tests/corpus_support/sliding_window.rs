use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::sliding_window::{Config, Request, SpecInput};

/// Canonical valid boundary JSON inputs matching the Lean `decide` examples and edge cases.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"windowMs":7,"maxWeight":5},"requests":[{"timestampMs":2,"cost":3},{"timestampMs":9,"cost":2},{"timestampMs":10,"cost":3},{"timestampMs":25,"cost":5}]}"#,
        ),
        String::from(
            r#"{"config":{"windowMs":100,"maxWeight":10},"requests":[{"timestampMs":150,"cost":4},{"timestampMs":80,"cost":7},{"timestampMs":150,"cost":6}]}"#,
        ),
        String::from(
            r#"{"config":{"windowMs":9007199254740991,"maxWeight":9007199254740991},"requests":[{"timestampMs":1,"cost":9007199254740991},{"timestampMs":9007199254740991,"cost":1}]}"#,
        ),
        String::from(
            r#"{"config":{"windowMs":0,"maxWeight":4},"requests":[{"timestampMs":10,"cost":2},{"timestampMs":10,"cost":3},{"timestampMs":11,"cost":4}]}"#,
        ),
    ]
}

/// Canonical invalid wire JSON inputs covering range, token syntax, and schema checks.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"config":{"windowMs":7,"maxWeight":5,"extra":1},"requests":[]}"#),
        String::from(r#"{"config":{"windowMs":9007199254740992,"maxWeight":5},"requests":[]}"#),
        String::from(
            r#"{"config":{"windowMs":7,"maxWeight":5},"requests":[{"timestampMs":2,"cost":-1}]}"#,
        ),
        String::from(r#"{"config":{"windowMs":7.5,"maxWeight":5},"requests":[]}"#),
        String::from(r#"{"config":{"windowMs":1e1,"maxWeight":5},"requests":[]}"#),
        String::from(r#"{"config":{"windowMs":-0,"maxWeight":5},"requests":[]}"#),
    ]
}

/// Deterministically maps arbitrary `u64` entropy words into a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_slice(entropy);
    let window_ms = match rng.next_u64() % 6 {
        0 => 0,
        1 => MAX_SAFE_INT,
        2..=4 => rng.next_bounded_u64(500).saturating_add(1),
        _ => rng.next_safe_uint(),
    };
    let max_weight = match rng.next_u64() % 6 {
        0 => 0,
        1 => MAX_SAFE_INT,
        2..=4 => rng.next_bounded_u64(50),
        _ => rng.next_safe_uint(),
    };

    let count = usize::try_from(rng.next_bounded_u64(24)).unwrap_or(0);
    let mut requests = Vec::with_capacity(count);
    let mut cursor_ms = rng.next_bounded_u64(1_000);

    for _ in 0..count {
        let span = window_ms.clamp(1, 1_000);
        let timestamp_ms = match rng.next_u64() % 4 {
            0 => cursor_ms,
            1 => {
                let delta = rng.next_bounded_u64(span.saturating_mul(3));
                cursor_ms = cursor_ms.saturating_add(delta).min(MAX_SAFE_INT);
                cursor_ms
            }
            2 => cursor_ms.saturating_sub(rng.next_bounded_u64(span)),
            _ => {
                let ts = rng.next_safe_uint();
                cursor_ms = cursor_ms.max(ts);
                ts
            }
        };
        let near_max = max_weight.saturating_add(5).min(MAX_SAFE_INT);
        let cost = match rng.next_u64() % 5 {
            0 => 0,
            1 => 1,
            2 | 3 => rng.next_bounded_u64(near_max),
            _ => rng.next_safe_uint(),
        };
        requests.push(Request { timestamp_ms, cost });
    }

    let input = SpecInput {
        config: Config {
            window_ms,
            max_weight,
        },
        requests,
    };
    serde_json::to_string(&input).unwrap_or_else(|_| {
        String::from(r#"{"config":{"windowMs":1,"maxWeight":0},"requests":[]}"#)
    })
}
