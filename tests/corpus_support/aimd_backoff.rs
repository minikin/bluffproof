use super::EntropyRng;
use std::fmt::Write as _;

/// Representative valid JSON payloads matching the Lean `decide` examples and boundaries.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350},"events":[{"kind":"ack"},{"kind":"ack"},{"kind":"ack"},{"kind":"ack"},{"kind":"loss"},{"kind":"loss"},{"kind":"loss"},{"kind":"ack"}]}"#,
        ),
        String::from(
            r#"{"config":{"minCwnd":20,"maxCwnd":5,"initSsthresh":4,"baseBackoffMs":900,"maxBackoffMs":150},"events":[{"kind":"loss"},{"kind":"ack"}]}"#,
        ),
        String::from(
            r#"{"config":{"minCwnd":0,"maxCwnd":5,"initSsthresh":3,"baseBackoffMs":0,"maxBackoffMs":50},"events":[{"kind":"ack"},{"kind":"loss"},{"kind":"loss"}]}"#,
        ),
        String::from(
            r#"{"config":{"minCwnd":3,"maxCwnd":9007199254740991,"initSsthresh":9007199254740991,"baseBackoffMs":5000000000000000,"maxBackoffMs":9007199254740991},"events":[{"kind":"loss"},{"kind":"loss"}]}"#,
        ),
    ]
}

/// Invalid JSON payloads that must be rejected by every wire parser.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350,"extra":1},"events":[]}"#,
        ),
        String::from(
            r#"{"config":{"minCwnd":2,"maxCwnd":9007199254740992,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350},"events":[]}"#,
        ),
        String::from(
            r#"{"config":{"minCwnd":-1,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350},"events":[]}"#,
        ),
        String::from(
            r#"{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":1.5,"maxBackoffMs":350},"events":[]}"#,
        ),
        String::from(
            r#"{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":1e1,"maxBackoffMs":350},"events":[]}"#,
        ),
        String::from(
            r#"{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":-0,"maxBackoffMs":350},"events":[]}"#,
        ),
    ]
}

/// Deterministically maps arbitrary `u64` entropy words into a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_slice(entropy);
    let min_cwnd = rng.next_safe_uint_cap(32);
    let max_cwnd = rng.next_safe_uint_cap(128);
    let init_ssthresh = rng.next_safe_uint_cap(128);
    let base_backoff_ms = rng.next_safe_uint_cap(500);
    let max_backoff_ms = rng.next_safe_uint_cap(5_000);
    let event_len = usize::try_from(rng.next_u64() % 24).unwrap_or(0);

    let mut out = String::with_capacity(256);
    let _ = write!(
        out,
        "{{\"config\":{{\"minCwnd\":{min_cwnd},\"maxCwnd\":{max_cwnd},\"initSsthresh\":{init_ssthresh},\"baseBackoffMs\":{base_backoff_ms},\"maxBackoffMs\":{max_backoff_ms}}},\"events\":["
    );

    for i in 0..event_len {
        if i > 0 {
            out.push(',');
        }
        let kind_str = if rng.next_u64().is_multiple_of(3) {
            "loss"
        } else {
            "ack"
        };
        let _ = write!(out, "{{\"kind\":\"{kind_str}\"}}");
    }
    out.push_str("]}");
    out
}
