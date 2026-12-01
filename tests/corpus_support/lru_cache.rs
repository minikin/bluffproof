use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::lru_cache::{CacheOp, CacheOpKind, SpecInput};

/// Returns representative valid boundary JSON payloads matching the Lean examples and edge cases.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"capacity":2,"ops":[{"kind":"put","key":1,"value":10},{"kind":"put","key":2,"value":20},{"kind":"get","key":1,"value":999},{"kind":"put","key":3,"value":30},{"kind":"get","key":2,"value":0},{"kind":"put","key":1,"value":99},{"kind":"get","key":1,"value":0}]}"#,
        ),
        String::from(
            r#"{"capacity":0,"ops":[{"kind":"put","key":7,"value":42},{"kind":"get","key":7,"value":0}]}"#,
        ),
        String::from(
            r#"{"capacity":9007199254740991,"ops":[{"kind":"put","key":42,"value":0},{"kind":"get","key":42,"value":5}]}"#,
        ),
        String::from(
            r#"{"capacity":1,"ops":[{"kind":"put","key":5,"value":1},{"kind":"put","key":5,"value":2},{"kind":"put","key":6,"value":3},{"kind":"get","key":5,"value":0}]}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"capacity":2,"ops":[],"extra":1}"#),
        String::from(r#"{"capacity":9007199254740992,"ops":[]}"#),
        String::from(r#"{"capacity":2,"ops":[{"kind":"put","key":-1,"value":1}]}"#),
        String::from(r#"{"capacity":1.5,"ops":[]}"#),
        String::from(r#"{"capacity":2,"ops":[{"kind":"get","key":1e1,"value":-0}]}"#),
    ]
}

fn pick_safe_uint(word: u64) -> u64 {
    match word % 7 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3..=5 => word % 12,
        _ => (word >> 11) % (MAX_SAFE_INT + 1),
    }
}

/// Deterministically maps `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let capacity = match next_word(entropy, 0, 3) % 7 {
        0 => 0,
        1 => 1,
        2..=5 => (next_word(entropy, 0, 3) % 6) + 1,
        _ => MAX_SAFE_INT,
    };
    let op_count = usize::try_from(next_word(entropy, 1, 5) % 24).unwrap_or(0);
    let mut ops = Vec::with_capacity(op_count);
    for i in 0..op_count {
        let base = 2 + i * 3;
        let kind = if next_word(entropy, base, u64::try_from(i).unwrap_or(0)).is_multiple_of(2) {
            CacheOpKind::Put
        } else {
            CacheOpKind::Get
        };
        let key = match next_word(entropy, base + 1, 0) % 5 {
            0..=3 => next_word(entropy, base + 1, 0) % 8,
            _ => pick_safe_uint(next_word(entropy, base + 1, 0)),
        };
        let value = pick_safe_uint(next_word(entropy, base + 2, 0));
        ops.push(CacheOp { kind, key, value });
    }

    serde_json::to_string(&SpecInput { capacity, ops })
        .unwrap_or_else(|_| String::from(r#"{"capacity":0,"ops":[]}"#))
}
