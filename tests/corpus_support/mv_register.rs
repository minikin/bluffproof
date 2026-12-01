use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::mv_register::{
    MAX_REPLICAS, RegisterOp, RegisterOpKind, Sibling, SpecInput,
};

/// Returns representative valid boundary JSON payloads matching the Lean examples and edge cases.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"nodeCount":2,"initial":[],"operations":[{"kind":"write","replica":0,"value":10,"peer":[]},{"kind":"merge","replica":0,"value":0,"peer":[{"value":20,"versionClock":[0,1]}]},{"kind":"merge","replica":0,"value":0,"peer":[{"value":5,"versionClock":[1,0]},{"value":30,"versionClock":[1,1]}]},{"kind":"write","replica":1,"value":40,"peer":[]},{"kind":"write","replica":2,"value":99,"peer":[]}]}"#,
        ),
        String::from(
            r#"{"nodeCount":2,"initial":[{"value":25,"versionClock":[1,2,99]},{"value":15,"versionClock":[1]},{"value":15,"versionClock":[1,2]}],"operations":[]}"#,
        ),
        String::from(
            r#"{"nodeCount":1,"initial":[{"value":7,"versionClock":[9007199254740991]}],"operations":[{"kind":"write","replica":0,"value":8,"peer":[]}]}"#,
        ),
        String::from(
            r#"{"nodeCount":100,"initial":[{"value":3,"versionClock":[1,2]}],"operations":[{"kind":"write","replica":0,"value":9,"peer":[]}]}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"nodeCount":2,"initial":[],"operations":[],"extra":1}"#),
        String::from(
            r#"{"nodeCount":2,"initial":[{"value":9007199254740992,"versionClock":[0,0]}],"operations":[]}"#,
        ),
        String::from(
            r#"{"nodeCount":2,"initial":[],"operations":[{"kind":"write","replica":-1,"value":1,"peer":[]}]}"#,
        ),
        String::from(r#"{"nodeCount":1.5,"initial":[],"operations":[]}"#),
        String::from(
            r#"{"nodeCount":2,"initial":[{"value":1,"versionClock":[1e1,-0]}],"operations":[]}"#,
        ),
    ]
}

fn pick_safe_uint(word: u64) -> u64 {
    match word % 8 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3 => MAX_SAFE_INT - 1,
        4..=6 => word % 20,
        _ => (word >> 11) % (MAX_SAFE_INT + 1),
    }
}

fn gen_siblings(entropy: &[u64], start_idx: usize, max_len: usize) -> Vec<Sibling> {
    let count =
        usize::try_from(next_word(entropy, start_idx, 0) % u64::try_from(max_len + 1).unwrap_or(1))
            .unwrap_or(0);
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let base = start_idx + 1 + i * 7;
        let value = pick_safe_uint(next_word(entropy, base, u64::try_from(i).unwrap_or(0)));
        let clock_len = usize::try_from(next_word(entropy, base + 1, 2) % 6).unwrap_or(0);
        let mut version_clock = Vec::with_capacity(clock_len);
        for c in 0..clock_len {
            version_clock.push(pick_safe_uint(next_word(entropy, base + 2 + c, 0)));
        }
        out.push(Sibling {
            value,
            version_clock,
        });
    }
    out
}

/// Deterministically maps `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let node_count = match next_word(entropy, 0, 2) % 7 {
        0 => 0,
        1..=4 => (next_word(entropy, 0, 2) % 5) + 1,
        5 => MAX_REPLICAS,
        _ => MAX_SAFE_INT,
    };
    let initial = gen_siblings(entropy, 1, 4);
    let op_count = usize::try_from(next_word(entropy, 32, 3) % 12).unwrap_or(0);
    let mut operations = Vec::with_capacity(op_count);
    for i in 0..op_count {
        let base = 33 + i * 32;
        let kind = if next_word(entropy, base, u64::try_from(i).unwrap_or(0)).is_multiple_of(2) {
            RegisterOpKind::Write
        } else {
            RegisterOpKind::Merge
        };
        let replica = match next_word(entropy, base + 1, 0) % 5 {
            0..=3 => next_word(entropy, base + 1, 0) % 6,
            _ => pick_safe_uint(next_word(entropy, base + 1, 0)),
        };
        let value = pick_safe_uint(next_word(entropy, base + 2, 1));
        let peer = gen_siblings(entropy, base + 3, 4);
        operations.push(RegisterOp {
            kind,
            replica,
            value,
            peer,
        });
    }

    serde_json::to_string(&SpecInput {
        node_count,
        initial,
        operations,
    })
    .unwrap_or_else(|_| String::from(r#"{"nodeCount":0,"initial":[],"operations":[]}"#))
}
