use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::gcra::{Config, Request, SpecInput};

/// Canonical valid boundary JSON inputs matching the Lean `decide` examples and edge cases.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"emissionInterval":7,"delayTolerance":11},"requests":[{"timestampMs":100,"cost":3},{"timestampMs":110,"cost":1},{"timestampMs":116,"cost":1},{"timestampMs":117,"cost":0},{"timestampMs":140,"cost":2}]}"#,
        ),
        String::from(
            r#"{"config":{"emissionInterval":9007199254740991,"delayTolerance":5},"requests":[{"timestampMs":10,"cost":2},{"timestampMs":9007199254740991,"cost":1}]}"#,
        ),
        String::from(
            r#"{"config":{"emissionInterval":0,"delayTolerance":3},"requests":[{"timestampMs":50,"cost":99},{"timestampMs":40,"cost":5}]}"#,
        ),
        String::from(
            r#"{"config":{"emissionInterval":9007199254740991,"delayTolerance":0},"requests":[]}"#,
        ),
    ]
}

/// Canonical invalid wire JSON inputs covering range, token syntax, and schema checks.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"emissionInterval":7,"delayTolerance":11,"extra":1},"requests":[]}"#,
        ),
        String::from(
            r#"{"config":{"emissionInterval":9007199254740992,"delayTolerance":11},"requests":[]}"#,
        ),
        String::from(
            r#"{"config":{"emissionInterval":7,"delayTolerance":11},"requests":[{"timestampMs":100,"cost":-1}]}"#,
        ),
        String::from(r#"{"config":{"emissionInterval":1.5,"delayTolerance":11},"requests":[]}"#),
        String::from(r#"{"config":{"emissionInterval":1e1,"delayTolerance":11},"requests":[]}"#),
        String::from(r#"{"config":{"emissionInterval":-0,"delayTolerance":11},"requests":[]}"#),
    ]
}

/// Deterministically maps arbitrary `u64` entropy words into a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_slice(entropy);
    let emission_interval = match rng.next_u64() % 6 {
        0 => 0,
        1 => MAX_SAFE_INT,
        2..=4 => rng.next_bounded_u64(64),
        _ => rng.next_safe_uint(),
    };
    let delay_tolerance = match rng.next_u64() % 6 {
        0 => 0,
        1 => MAX_SAFE_INT,
        2..=4 => rng.next_bounded_u64(256),
        _ => rng.next_safe_uint(),
    };

    let count = usize::try_from(rng.next_bounded_u64(24)).unwrap_or(0);
    let mut requests = Vec::with_capacity(count);
    let mut cursor_ms = rng.next_bounded_u64(1_000);

    for _ in 0..count {
        let timestamp_ms = match rng.next_u64() % 4 {
            0 => cursor_ms,
            1 => {
                let delta = rng.next_bounded_u64(100).saturating_add(1);
                cursor_ms = cursor_ms.saturating_add(delta).min(MAX_SAFE_INT);
                cursor_ms
            }
            2 => cursor_ms.saturating_sub(rng.next_bounded_u64(100)),
            _ => {
                let ts = rng.next_safe_uint();
                cursor_ms = cursor_ms.max(ts);
                ts
            }
        };
        let cost = match rng.next_u64() % 5 {
            0 => 0,
            1 => 1,
            2 | 3 => rng.next_bounded_u64(16),
            _ => rng.next_safe_uint(),
        };
        requests.push(Request { timestamp_ms, cost });
    }

    let input = SpecInput {
        config: Config {
            emission_interval,
            delay_tolerance,
        },
        requests,
    };
    serde_json::to_string(&input).unwrap_or_else(|_| {
        String::from(r#"{"config":{"emissionInterval":0,"delayTolerance":0},"requests":[]}"#)
    })
}
