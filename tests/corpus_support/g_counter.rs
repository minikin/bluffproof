use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::g_counter::{CounterOp, CounterOpKind, SpecInput};

/// Returns representative valid boundary JSON payloads matching the specification traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initial":[2,5,1],"operations":[]}"#),
        String::from(
            r#"{"initial":[1,0,2],"operations":[{"op":"increment","replica":1,"delta":4,"peer":[]},{"op":"increment","replica":5,"delta":3,"peer":[]},{"op":"merge","replica":0,"delta":0,"peer":[0,7,1]},{"op":"merge","replica":0,"delta":0,"peer":[3,2,2,5]},{"op":"increment","replica":3,"delta":2,"peer":[]}]}"#,
        ),
        String::from(
            r#"{"initial":[],"operations":[{"op":"increment","replica":0,"delta":2,"peer":[]},{"op":"merge","replica":0,"delta":0,"peer":[4,1]},{"op":"increment","replica":0,"delta":0,"peer":[]}]}"#,
        ),
        String::from(
            r#"{"initial":[9007199254740990,5],"operations":[{"op":"increment","replica":0,"delta":10,"peer":[]},{"op":"merge","replica":0,"delta":0,"peer":[1,100]}]}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initial":[1],"operations":[],"extra":1}"#),
        String::from(r#"{"initial":[9007199254740992],"operations":[]}"#),
        String::from(
            r#"{"initial":[1],"operations":[{"op":"increment","replica":0,"delta":-1,"peer":[]}]}"#,
        ),
        String::from(r#"{"initial":[1.5],"operations":[]}"#),
        String::from(
            r#"{"initial":[0],"operations":[{"op":"merge","replica":1e1,"delta":-0,"peer":[]}]}"#,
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

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let init_len = usize::try_from(next_word(entropy, 0, 3) % 7).unwrap_or(0);
    let mut initial = Vec::with_capacity(init_len);
    for i in 0..init_len {
        initial.push(pick_safe_uint(next_word(entropy, 1 + i, 0)));
    }

    let op_count = usize::try_from(next_word(entropy, 8, 4) % 20).unwrap_or(0);
    let mut operations = Vec::with_capacity(op_count);
    for i in 0..op_count {
        let base = 9 + i * 6;
        let w_kind = next_word(entropy, base, u64::try_from(i).unwrap_or(0));
        let op = if w_kind.is_multiple_of(2) {
            CounterOpKind::Increment
        } else {
            CounterOpKind::Merge
        };
        let replica = match next_word(entropy, base + 1, 0) % 5 {
            0..=3 => next_word(entropy, base + 1, 0) % 8,
            _ => pick_safe_uint(next_word(entropy, base + 1, 0)),
        };
        let delta = pick_safe_uint(next_word(entropy, base + 2, 1));
        let peer_len = usize::try_from(next_word(entropy, base + 3, 0) % 7).unwrap_or(0);
        let mut peer = Vec::with_capacity(peer_len);
        for j in 0..peer_len {
            peer.push(pick_safe_uint(next_word(entropy, base + 4 + j, 0)));
        }
        operations.push(CounterOp {
            op,
            replica,
            delta,
            peer,
        });
    }

    serde_json::to_string(&SpecInput {
        initial,
        operations,
    })
    .unwrap_or_else(|_| String::from(r#"{"initial":[],"operations":[]}"#))
}
