use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::pn_counter::{PnOp, PnOpKind, PnState, SpecInput};

/// Returns representative valid boundary JSON payloads matching the specification traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initial":{"p":[5,1],"n":[2,8]},"operations":[]}"#),
        String::from(
            r#"{"initial":{"p":[2,0],"n":[1,0]},"operations":[{"op":"increment","replica":1,"delta":5,"peer":{"p":[],"n":[]}},{"op":"decrement","replica":0,"delta":9,"peer":{"p":[],"n":[]}},{"op":"decrement","replica":4,"delta":3,"peer":{"p":[],"n":[]}},{"op":"merge","replica":0,"delta":0,"peer":{"p":[1,7,2],"n":[3,1]}},{"op":"increment","replica":2,"delta":4,"peer":{"p":[],"n":[]}}]}"#,
        ),
        String::from(
            r#"{"initial":{"p":[],"n":[]},"operations":[{"op":"increment","replica":0,"delta":2,"peer":{"p":[],"n":[]}},{"op":"merge","replica":0,"delta":0,"peer":{"p":[1,3],"n":[5]}},{"op":"decrement","replica":0,"delta":2,"peer":{"p":[],"n":[]}}]}"#,
        ),
        String::from(
            r#"{"initial":{"p":[9007199254740990,4],"n":[10]},"operations":[{"op":"increment","replica":0,"delta":5,"peer":{"p":[],"n":[]}},{"op":"decrement","replica":0,"delta":2,"peer":{"p":[],"n":[]}}]}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initial":{"p":[1],"n":[0]},"operations":[],"extra":1}"#),
        String::from(r#"{"initial":{"p":[9007199254740992],"n":[0]},"operations":[]}"#),
        String::from(
            r#"{"initial":{"p":[1],"n":[0]},"operations":[{"op":"increment","replica":0,"delta":-1,"peer":{"p":[],"n":[]}}]}"#,
        ),
        String::from(r#"{"initial":{"p":[1.5],"n":[0]},"operations":[]}"#),
        String::from(
            r#"{"initial":{"p":[0],"n":[0]},"operations":[{"op":"merge","replica":1e1,"delta":-0,"peer":{"p":[],"n":[]}}]}"#,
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

fn gen_vec(entropy: &[u64], offset: usize) -> Vec<u64> {
    let len = usize::try_from(next_word(entropy, offset, 2) % 6).unwrap_or(0);
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        out.push(pick_safe_uint(next_word(entropy, offset + 1 + i, 0)));
    }
    out
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let initial = PnState {
        p: gen_vec(entropy, 0),
        n: gen_vec(entropy, 7),
    };

    let op_count = usize::try_from(next_word(entropy, 14, 4) % 16).unwrap_or(0);
    let mut operations = Vec::with_capacity(op_count);
    for i in 0..op_count {
        let base = 15 + i * 16;
        let op = match next_word(entropy, base, u64::try_from(i).unwrap_or(0)) % 3 {
            0 => PnOpKind::Increment,
            1 => PnOpKind::Decrement,
            _ => PnOpKind::Merge,
        };
        let replica_word = next_word(entropy, base + 1, 0);
        let replica = match replica_word % 5 {
            0..=3 => replica_word % 7,
            _ => pick_safe_uint(replica_word),
        };
        let delta = pick_safe_uint(next_word(entropy, base + 2, 1));
        let peer = PnState {
            p: gen_vec(entropy, base + 3),
            n: gen_vec(entropy, base + 9),
        };
        operations.push(PnOp {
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
    .unwrap_or_else(|_| String::from(r#"{"initial":{"p":[],"n":[]},"operations":[]}"#))
}
