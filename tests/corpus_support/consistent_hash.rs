use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::consistent_hash::{SpecInput, VNode};

/// Returns representative valid boundary JSON payloads matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"vnodes":[{"hash":10,"nodeId":2},{"hash":25,"nodeId":1},{"hash":40,"nodeId":2},{"hash":70,"nodeId":3}],"keyHash":30,"replicationFactor":3}"#,
        ),
        String::from(
            r#"{"vnodes":[{"hash":5,"nodeId":10},{"hash":15,"nodeId":10},{"hash":30,"nodeId":20}],"keyHash":99,"replicationFactor":5}"#,
        ),
        String::from(r#"{"vnodes":[],"keyHash":42,"replicationFactor":3}"#),
        String::from(
            r#"{"vnodes":[{"hash":100,"nodeId":7},{"hash":9007199254740991,"nodeId":9}],"keyHash":9007199254740991,"replicationFactor":0}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"vnodes":[],"keyHash":0,"replicationFactor":1,"extra":1}"#),
        String::from(
            r#"{"vnodes":[{"hash":9007199254740992,"nodeId":1}],"keyHash":0,"replicationFactor":1}"#,
        ),
        String::from(r#"{"vnodes":[{"hash":10,"nodeId":-1}],"keyHash":0,"replicationFactor":1}"#),
        String::from(r#"{"vnodes":[{"hash":10.5,"nodeId":1}],"keyHash":0,"replicationFactor":1}"#),
        String::from(r#"{"vnodes":[],"keyHash":1e1,"replicationFactor":-0}"#),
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
    let vnode_count = usize::try_from(next_word(entropy, 0, 4) % 16).unwrap_or(0);
    let mut vnodes = Vec::with_capacity(vnode_count);
    for i in 0..vnode_count {
        let base = 1 + i * 2;
        let hash = pick_safe_uint(next_word(entropy, base, u64::try_from(i).unwrap_or(0) * 13));
        let node_word = next_word(entropy, base + 1, u64::try_from(i).unwrap_or(0));
        let node_id = match node_word % 5 {
            0..=3 => node_word % 6,
            _ => pick_safe_uint(node_word),
        };
        vnodes.push(VNode { hash, node_id });
    }
    if !next_word(entropy, 40, 0).is_multiple_of(4) {
        vnodes.sort_by_key(|v| v.hash);
    }

    let key_hash = if !vnodes.is_empty() && next_word(entropy, 41, 0).is_multiple_of(3) {
        let idx = usize::try_from(next_word(entropy, 42, 0)).unwrap_or(0) % vnodes.len();
        vnodes[idx].hash
    } else {
        pick_safe_uint(next_word(entropy, 41, 25))
    };

    let rep_word = next_word(entropy, 43, 3);
    let replication_factor = match rep_word % 6 {
        0 => 0,
        1..=4 => rep_word % 8,
        _ => pick_safe_uint(rep_word),
    };

    serde_json::to_string(&SpecInput {
        vnodes,
        key_hash,
        replication_factor,
    })
    .unwrap_or_else(|_| String::from(r#"{"vnodes":[],"keyHash":0,"replicationFactor":0}"#))
}
