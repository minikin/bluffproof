use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::ring_buffer::{OpKind, RingOp, SpecInput};

/// Returns representative valid boundary JSON payloads matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"capacity":3,"ops":[{"kind":"push","value":10},{"kind":"push","value":20},{"kind":"push","value":30},{"kind":"push","value":40},{"kind":"pushOverwrite","value":50},{"kind":"pop","value":0},{"kind":"pop","value":0},{"kind":"pop","value":0},{"kind":"pop","value":0}]}"#,
        ),
        String::from(
            r#"{"capacity":0,"ops":[{"kind":"push","value":1},{"kind":"pushOverwrite","value":2},{"kind":"pop","value":0}]}"#,
        ),
        String::from(
            r#"{"capacity":2,"ops":[{"kind":"pushOverwrite","value":7},{"kind":"pushOverwrite","value":8},{"kind":"pushOverwrite","value":9},{"kind":"pop","value":0}]}"#,
        ),
        String::from(
            r#"{"capacity":9007199254740991,"ops":[{"kind":"push","value":9007199254740991},{"kind":"pushOverwrite","value":42},{"kind":"pop","value":0}]}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"capacity":2,"ops":[],"extra":1}"#),
        String::from(r#"{"capacity":9007199254740992,"ops":[]}"#),
        String::from(r#"{"capacity":2,"ops":[{"kind":"push","value":-1}]}"#),
        String::from(r#"{"capacity":2.5,"ops":[]}"#),
        String::from(r#"{"capacity":1e1,"ops":[{"kind":"pop","value":-0}]}"#),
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
    let cap_word = next_word(entropy, 0, 3);
    let capacity = match cap_word % 8 {
        0 => 0,
        1..=5 => 1 + (cap_word % 6),
        6 => MAX_SAFE_INT,
        _ => pick_safe_uint(cap_word),
    };

    let op_count = usize::try_from(next_word(entropy, 1, 5) % 24).unwrap_or(0);
    let mut ops = Vec::with_capacity(op_count);
    for i in 0..op_count {
        let base = 2 + i * 2;
        let kind = match next_word(entropy, base, u64::try_from(i).unwrap_or(0)) % 3 {
            0 => OpKind::Push,
            1 => OpKind::PushOverwrite,
            _ => OpKind::Pop,
        };
        let value = pick_safe_uint(next_word(entropy, base + 1, u64::try_from(i).unwrap_or(0)));
        ops.push(RingOp { kind, value });
    }

    serde_json::to_string(&SpecInput { capacity, ops })
        .unwrap_or_else(|_| String::from(r#"{"capacity":0,"ops":[]}"#))
}
