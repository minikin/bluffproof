use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::lww_register::{LwwOp, LwwOpKind, RegisterState, SpecInput};

/// Returns representative valid boundary JSON payloads matching the specification traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initial":{"value":7,"timestamp":3,"nodeId":2},"operations":[]}"#),
        String::from(
            r#"{"initial":{"value":10,"timestamp":5,"nodeId":2},"operations":[{"op":"write","value":20,"timestamp":4,"nodeId":9},{"op":"write","value":30,"timestamp":5,"nodeId":1},{"op":"merge","value":40,"timestamp":5,"nodeId":4},{"op":"write","value":50,"timestamp":5,"nodeId":4},{"op":"merge","value":15,"timestamp":8,"nodeId":0}]}"#,
        ),
        String::from(
            r#"{"initial":{"value":100,"timestamp":1,"nodeId":3},"operations":[{"op":"merge","value":99,"timestamp":1,"nodeId":3},{"op":"write","value":100,"timestamp":1,"nodeId":3},{"op":"write","value":0,"timestamp":2,"nodeId":0}]}"#,
        ),
        String::from(
            r#"{"initial":{"value":0,"timestamp":9007199254740990,"nodeId":1},"operations":[{"op":"write","value":9007199254740991,"timestamp":9007199254740990,"nodeId":5},{"op":"merge","value":42,"timestamp":9007199254740991,"nodeId":0},{"op":"write","value":99,"timestamp":9007199254740991,"nodeId":0}]}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"initial":{"value":1,"timestamp":0,"nodeId":0},"operations":[],"extra":1}"#,
        ),
        String::from(
            r#"{"initial":{"value":9007199254740992,"timestamp":0,"nodeId":0},"operations":[]}"#,
        ),
        String::from(
            r#"{"initial":{"value":1,"timestamp":0,"nodeId":0},"operations":[{"op":"write","value":1,"timestamp":-1,"nodeId":0}]}"#,
        ),
        String::from(r#"{"initial":{"value":1.5,"timestamp":0,"nodeId":0},"operations":[]}"#),
        String::from(
            r#"{"initial":{"value":0,"timestamp":0,"nodeId":0},"operations":[{"op":"merge","value":1,"timestamp":1e1,"nodeId":-0}]}"#,
        ),
    ]
}

fn pick_safe_uint(word: u64) -> u64 {
    match word % 8 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3 => MAX_SAFE_INT - 1,
        4..=6 => word % 100,
        _ => (word >> 11) % (MAX_SAFE_INT + 1),
    }
}

fn pick_small_or_boundary(word: u64) -> u64 {
    match word % 6 {
        0..=3 => word % 12,
        _ => pick_safe_uint(word),
    }
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let initial = RegisterState {
        value: pick_safe_uint(next_word(entropy, 0, 1)),
        timestamp: pick_small_or_boundary(next_word(entropy, 1, 0)),
        node_id: pick_small_or_boundary(next_word(entropy, 2, 0)),
    };

    let op_count = usize::try_from(next_word(entropy, 3, 4) % 24).unwrap_or(0);
    let mut operations = Vec::with_capacity(op_count);
    for i in 0..op_count {
        let base = 4 + i * 4;
        let op = if next_word(entropy, base, u64::try_from(i).unwrap_or(0)).is_multiple_of(2) {
            LwwOpKind::Write
        } else {
            LwwOpKind::Merge
        };
        operations.push(LwwOp {
            op,
            value: pick_safe_uint(next_word(entropy, base + 1, 0)),
            timestamp: pick_small_or_boundary(next_word(entropy, base + 2, 1)),
            node_id: pick_small_or_boundary(next_word(entropy, base + 3, 0)),
        });
    }

    serde_json::to_string(&SpecInput {
        initial,
        operations,
    })
    .unwrap_or_else(|_| {
        String::from(r#"{"initial":{"value":0,"timestamp":0,"nodeId":0},"operations":[]}"#)
    })
}
