use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::lease_lock::{LeaseOp, LeaseOpKind, SpecInput};

/// Returns representative valid boundary JSON payloads matching the specification traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"operations":[]}"#),
        String::from(
            r#"{"operations":[{"op":"acquire","clientId":1,"nowMs":100,"ttlMs":15},{"op":"renew","clientId":2,"nowMs":105,"ttlMs":10},{"op":"renew","clientId":1,"nowMs":108,"ttlMs":12},{"op":"acquire","clientId":3,"nowMs":119,"ttlMs":5},{"op":"renew","clientId":1,"nowMs":120,"ttlMs":10},{"op":"acquire","clientId":3,"nowMs":120,"ttlMs":7},{"op":"release","clientId":3,"nowMs":123,"ttlMs":0}]}"#,
        ),
        String::from(
            r#"{"operations":[{"op":"acquire","clientId":0,"nowMs":50,"ttlMs":0},{"op":"acquire","clientId":0,"nowMs":50,"ttlMs":20},{"op":"release","clientId":1,"nowMs":40,"ttlMs":0},{"op":"renew","clientId":0,"nowMs":30,"ttlMs":25},{"op":"release","clientId":0,"nowMs":75,"ttlMs":0}]}"#,
        ),
        String::from(
            r#"{"operations":[{"op":"acquire","clientId":9007199254740991,"nowMs":9007199254740990,"ttlMs":9007199254740991},{"op":"acquire","clientId":2,"nowMs":9007199254740991,"ttlMs":10}]}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"operations":[],"extra":1}"#),
        String::from(
            r#"{"operations":[{"op":"acquire","clientId":1,"nowMs":9007199254740992,"ttlMs":10}]}"#,
        ),
        String::from(r#"{"operations":[{"op":"acquire","clientId":1,"nowMs":-1,"ttlMs":10}]}"#),
        String::from(r#"{"operations":[{"op":"acquire","clientId":1,"nowMs":10,"ttlMs":1.5}]}"#),
        String::from(r#"{"operations":[{"op":"acquire","clientId":1,"nowMs":1e1,"ttlMs":-0}]}"#),
    ]
}

fn pick_safe_uint(word: u64) -> u64 {
    match word % 8 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3 => MAX_SAFE_INT - 1,
        4..=6 => word % 200,
        _ => (word >> 11) % (MAX_SAFE_INT + 1),
    }
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let op_count = usize::try_from(next_word(entropy, 0, 4) % 25).unwrap_or(0);
    let mut operations = Vec::with_capacity(op_count);
    let mut clock = next_word(entropy, 1, 100) % 500;

    for i in 0..op_count {
        let w_kind = next_word(entropy, 2 + i * 4, u64::try_from(i).unwrap_or(0));
        let w_client = next_word(entropy, 3 + i * 4, 1);
        let w_time = next_word(entropy, 4 + i * 4, 10);
        let w_ttl = next_word(entropy, 5 + i * 4, 20);

        let op = match w_kind % 3 {
            0 => LeaseOpKind::Acquire,
            1 => LeaseOpKind::Renew,
            _ => LeaseOpKind::Release,
        };
        let client_id = match w_client % 6 {
            0..=3 => w_client % 4,
            4 => MAX_SAFE_INT,
            _ => pick_safe_uint(w_client),
        };
        let now_ms = match w_time % 5 {
            0 => clock,
            1 | 2 => {
                clock = clock.saturating_add((w_time % 50) + 1).min(MAX_SAFE_INT);
                clock
            }
            3 => clock.saturating_sub((w_time % 30) + 1),
            _ => {
                let exact = pick_safe_uint(w_time);
                clock = clock.max(exact);
                exact
            }
        };
        let ttl_ms = match w_ttl % 6 {
            0 => 0,
            1 => 1,
            2..=4 => (w_ttl % 40) + 1,
            _ => pick_safe_uint(w_ttl),
        };
        operations.push(LeaseOp {
            op,
            client_id,
            now_ms,
            ttl_ms,
        });
    }

    serde_json::to_string(&SpecInput { operations })
        .unwrap_or_else(|_| String::from(r#"{"operations":[]}"#))
}
