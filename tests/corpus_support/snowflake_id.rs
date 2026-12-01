use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::snowflake_id::{
    AllocRequest, Config, MAX_REL_TS, MAX_SEQ_CAP, MAX_WORKER_ID, SpecInput,
};

/// Returns representative valid boundary JSON payloads matching the specification traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"epochMs":1000,"workerId":5,"initialTimeMs":1010,"maxSeq":2},"requests":[{"requestId":1,"timestampMs":1010},{"requestId":2,"timestampMs":1010},{"requestId":3,"timestampMs":1010},{"requestId":4,"timestampMs":1005},{"requestId":5,"timestampMs":1015}]}"#,
        ),
        String::from(
            r#"{"config":{"epochMs":500,"workerId":300,"initialTimeMs":400,"maxSeq":0},"requests":[{"requestId":10,"timestampMs":450},{"requestId":11,"timestampMs":450}]}"#,
        ),
        String::from(
            r#"{"config":{"epochMs":0,"workerId":1,"initialTimeMs":34359738367,"maxSeq":1},"requests":[{"requestId":1,"timestampMs":34359738367},{"requestId":2,"timestampMs":34359738367},{"requestId":3,"timestampMs":34359738367}]}"#,
        ),
        String::from(
            r#"{"config":{"epochMs":9007199254740991,"workerId":9007199254740991,"initialTimeMs":0,"maxSeq":9007199254740991},"requests":[]}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"epochMs":0,"workerId":1,"initialTimeMs":0,"maxSeq":1,"extra":1},"requests":[]}"#,
        ),
        String::from(
            r#"{"config":{"epochMs":0,"workerId":1,"initialTimeMs":9007199254740992,"maxSeq":1},"requests":[]}"#,
        ),
        String::from(
            r#"{"config":{"epochMs":0,"workerId":1,"initialTimeMs":0,"maxSeq":1},"requests":[{"requestId":1,"timestampMs":-1}]}"#,
        ),
        String::from(
            r#"{"config":{"epochMs":0,"workerId":1,"initialTimeMs":1.5,"maxSeq":1},"requests":[]}"#,
        ),
        String::from(
            r#"{"config":{"epochMs":1e1,"workerId":-0,"initialTimeMs":0,"maxSeq":1},"requests":[]}"#,
        ),
    ]
}

fn pick_safe_uint(word: u64) -> u64 {
    match word % 8 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3 => MAX_REL_TS,
        4..=6 => word % 2_000,
        _ => (word >> 11) % (MAX_SAFE_INT + 1),
    }
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let w_epoch = next_word(entropy, 0, 1_000);
    let epoch_ms = if w_epoch % 5 == 4 {
        pick_safe_uint(w_epoch)
    } else {
        w_epoch % 10_000
    };
    let worker_id = match next_word(entropy, 1, 3) % 5 {
        0 => 0,
        1 => MAX_WORKER_ID,
        2 => MAX_SAFE_INT,
        _ => next_word(entropy, 1, 3) % 400,
    };
    let initial_time_ms = match next_word(entropy, 2, 10) % 5 {
        0 => epoch_ms,
        1 => epoch_ms.saturating_sub(50),
        2 | 3 => epoch_ms
            .saturating_add(next_word(entropy, 2, 10) % 100)
            .min(MAX_SAFE_INT),
        _ => pick_safe_uint(next_word(entropy, 2, 10)),
    };
    let max_seq = match next_word(entropy, 3, 2) % 6 {
        0 => 0,
        1 => 1,
        2 | 3 => next_word(entropy, 3, 2) % 6,
        4 => MAX_SEQ_CAP,
        _ => MAX_SAFE_INT,
    };

    let req_count = usize::try_from(next_word(entropy, 4, 5) % 25).unwrap_or(0);
    let mut requests = Vec::with_capacity(req_count);
    let mut clock = initial_time_ms.max(epoch_ms);

    for i in 0..req_count {
        let w_ts = next_word(entropy, 5 + i, u64::try_from(i).unwrap_or(0));
        let timestamp_ms = match w_ts % 5 {
            0 => clock,
            1 => clock.saturating_sub((w_ts % 20) + 1),
            2 | 3 => {
                clock = clock.saturating_add((w_ts % 15) + 1).min(MAX_SAFE_INT);
                clock
            }
            _ => {
                let exact = pick_safe_uint(w_ts);
                clock = clock.max(exact);
                exact
            }
        };
        requests.push(AllocRequest {
            request_id: u64::try_from(i).unwrap_or(0) + 1,
            timestamp_ms,
        });
    }

    let input = SpecInput {
        config: Config {
            epoch_ms,
            worker_id,
            initial_time_ms,
            max_seq,
        },
        requests,
    };
    serde_json::to_string(&input).unwrap_or_else(|_| {
        String::from(
            r#"{"config":{"epochMs":0,"workerId":0,"initialTimeMs":0,"maxSeq":0},"requests":[]}"#,
        )
    })
}
