use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use std::fmt::Write as _;

/// Representative valid JSON payloads matching the Lean `decide` examples and boundaries.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"failureThreshold":2,"openTimeoutMs":50,"halfOpenSuccesses":3},"events":[{"kind":"probe","timestampMs":10},{"kind":"failure","timestampMs":20},{"kind":"failure","timestampMs":35},{"kind":"probe","timestampMs":84},{"kind":"success","timestampMs":84},{"kind":"probe","timestampMs":85},{"kind":"success","timestampMs":90},{"kind":"failure","timestampMs":97},{"kind":"probe","timestampMs":147},{"kind":"success","timestampMs":150},{"kind":"success","timestampMs":160},{"kind":"success","timestampMs":170}]}"#,
        ),
        String::from(
            r#"{"config":{"failureThreshold":0,"openTimeoutMs":25,"halfOpenSuccesses":0},"events":[{"kind":"failure","timestampMs":100},{"kind":"probe","timestampMs":60},{"kind":"success","timestampMs":125}]}"#,
        ),
        String::from(
            r#"{"config":{"failureThreshold":3,"openTimeoutMs":100,"halfOpenSuccesses":2},"events":[{"kind":"failure","timestampMs":9007199254740990},{"kind":"failure","timestampMs":9007199254740990},{"kind":"success","timestampMs":9007199254740990},{"kind":"failure","timestampMs":9007199254740991},{"kind":"failure","timestampMs":9007199254740991},{"kind":"failure","timestampMs":9007199254740991},{"kind":"probe","timestampMs":9007199254740991}]}"#,
        ),
        String::from(
            r#"{"config":{"failureThreshold":3,"openTimeoutMs":40,"halfOpenSuccesses":2},"events":[]}"#,
        ),
    ]
}

/// Invalid JSON payloads that must be rejected by every wire parser.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"failureThreshold":2,"openTimeoutMs":50,"halfOpenSuccesses":3,"extra":1},"events":[]}"#,
        ),
        String::from(
            r#"{"config":{"failureThreshold":9007199254740992,"openTimeoutMs":50,"halfOpenSuccesses":3},"events":[]}"#,
        ),
        String::from(
            r#"{"config":{"failureThreshold":2,"openTimeoutMs":50,"halfOpenSuccesses":3},"events":[{"kind":"probe","timestampMs":-1}]}"#,
        ),
        String::from(
            r#"{"config":{"failureThreshold":2,"openTimeoutMs":1.5,"halfOpenSuccesses":3},"events":[]}"#,
        ),
        String::from(
            r#"{"config":{"failureThreshold":2,"openTimeoutMs":1e1,"halfOpenSuccesses":3},"events":[]}"#,
        ),
        String::from(
            r#"{"config":{"failureThreshold":2,"openTimeoutMs":-0,"halfOpenSuccesses":3},"events":[]}"#,
        ),
    ]
}

/// Deterministically maps arbitrary `u64` entropy words into a valid [`SpecInput`] JSON string.
#[must_use]
fn pick_threshold(rng: &mut EntropyRng) -> u64 {
    let r = rng.next_u64();
    match r % 10 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        _ => 1 + (r >> 8) % 6,
    }
}

fn pick_timeout(rng: &mut EntropyRng) -> u64 {
    let r = rng.next_u64();
    match r % 10 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        _ => (r >> 8) % 200,
    }
}

pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_slice(entropy);
    let failure_threshold = pick_threshold(&mut rng);
    let open_timeout_ms = pick_timeout(&mut rng);
    let half_open_successes = pick_threshold(&mut rng);
    let event_len = usize::try_from(rng.next_u64() % 20).unwrap_or(0);

    let mut out = String::with_capacity(256);
    let _ = write!(
        out,
        "{{\"config\":{{\"failureThreshold\":{failure_threshold},\"openTimeoutMs\":{open_timeout_ms},\"halfOpenSuccesses\":{half_open_successes}}},\"events\":["
    );

    let mut high_ts = 0_u64;
    for i in 0..event_len {
        if i > 0 {
            out.push(',');
        }
        let kind_str = match rng.next_u64() % 3 {
            0 => "probe",
            1 => "success",
            _ => "failure",
        };
        let ts_mode = rng.next_u64();
        let ts = match ts_mode % 8 {
            0 => high_ts,
            1 => high_ts.saturating_sub(1 + (ts_mode >> 8) % 40),
            2 => MAX_SAFE_INT,
            3 => (ts_mode >> 8) % (MAX_SAFE_INT + 1),
            _ => {
                let delta = (ts_mode >> 8) % 150;
                high_ts = high_ts.saturating_add(delta).min(MAX_SAFE_INT);
                high_ts
            }
        };
        if ts > high_ts {
            high_ts = ts;
        }
        let _ = write!(out, "{{\"kind\":\"{kind_str}\",\"timestampMs\":{ts}}}");
    }
    out.push_str("]}");
    out
}
