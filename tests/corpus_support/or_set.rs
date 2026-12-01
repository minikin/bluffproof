use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::or_set::{OrSetOp, OrSetOpKind, OrSetState, SpecInput, TagPair};

/// Returns valid boundary JSON payloads matching the Lean examples and edge cases.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initial":{"live":[],"tombstones":[]},"operations":[]}"#),
        String::from(
            r#"{"initial":{"live":[{"elem":10,"tag":1}],"tombstones":[]},"operations":[{"kind":"add","elem":20,"peerLive":[],"peerTombstones":[]},{"kind":"remove","elem":10,"peerLive":[],"peerTombstones":[]},{"kind":"remove","elem":99,"peerLive":[],"peerTombstones":[]},{"kind":"merge","elem":0,"peerLive":[{"elem":10,"tag":3},{"elem":30,"tag":4}],"peerTombstones":[{"elem":20,"tag":2}]}]}"#,
        ),
        String::from(
            r#"{"initial":{"live":[],"tombstones":[]},"operations":[{"kind":"add","elem":5,"peerLive":[],"peerTombstones":[]},{"kind":"remove","elem":5,"peerLive":[],"peerTombstones":[]},{"kind":"add","elem":5,"peerLive":[],"peerTombstones":[]}]}"#,
        ),
        String::from(
            r#"{"initial":{"live":[{"elem":7,"tag":9007199254740991},{"elem":7,"tag":9007199254740991}],"tombstones":[{"elem":8,"tag":4}]},"operations":[{"kind":"add","elem":9,"peerLive":[],"peerTombstones":[]},{"kind":"merge","elem":0,"peerLive":[{"elem":8,"tag":4}],"peerTombstones":[]}]}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initial":{"live":[],"tombstones":[]},"operations":[],"extra":1}"#),
        String::from(
            r#"{"initial":{"live":[{"elem":1,"tag":9007199254740992}],"tombstones":[]},"operations":[]}"#,
        ),
        String::from(
            r#"{"initial":{"live":[],"tombstones":[]},"operations":[{"kind":"add","elem":-1,"peerLive":[],"peerTombstones":[]}]}"#,
        ),
        String::from(
            r#"{"initial":{"live":[{"elem":1.5,"tag":0}],"tombstones":[]},"operations":[]}"#,
        ),
        String::from(
            r#"{"initial":{"live":[],"tombstones":[]},"operations":[{"kind":"remove","elem":1e1,"peerLive":[],"peerTombstones":[]}]}"#,
        ),
    ]
}

fn pick_elem(word: u64) -> u64 {
    match word % 6 {
        0 => 0,
        1 => MAX_SAFE_INT,
        2..=4 => word % 8,
        _ => (word >> 11) % (MAX_SAFE_INT + 1),
    }
}

fn pick_tag(word: u64) -> u64 {
    match word % 8 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3 => MAX_SAFE_INT - 1,
        4..=6 => (word % 30) + 1,
        _ => (word >> 11) % (MAX_SAFE_INT + 1),
    }
}

fn gen_pair_vec(entropy: &[u64], start_idx: usize, max_len: usize) -> Vec<TagPair> {
    let count =
        usize::try_from(next_word(entropy, start_idx, 0) % u64::try_from(max_len + 1).unwrap_or(1))
            .unwrap_or(0);
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let elem = pick_elem(next_word(
            entropy,
            start_idx + 1 + i * 2,
            u64::try_from(i).unwrap_or(0),
        ));
        let tag = pick_tag(next_word(
            entropy,
            start_idx + 2 + i * 2,
            u64::try_from(i + 1).unwrap_or(1),
        ));
        out.push(TagPair { elem, tag });
    }
    out
}

/// Deterministically maps `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let initial = OrSetState {
        live: gen_pair_vec(entropy, 0, 5),
        tombstones: gen_pair_vec(entropy, 12, 4),
    };
    let op_count = usize::try_from(next_word(entropy, 24, 4) % 14).unwrap_or(0);
    let mut operations = Vec::with_capacity(op_count);
    for i in 0..op_count {
        let base = 25 + i * 16;
        let kind = match next_word(entropy, base, u64::try_from(i).unwrap_or(0)) % 3 {
            0 => OrSetOpKind::Add,
            1 => OrSetOpKind::Remove,
            _ => OrSetOpKind::Merge,
        };
        let elem = pick_elem(next_word(entropy, base + 1, u64::try_from(i).unwrap_or(0)));
        let peer_live = gen_pair_vec(entropy, base + 2, 4);
        let peer_tombstones = gen_pair_vec(entropy, base + 9, 4);
        operations.push(OrSetOp {
            kind,
            elem,
            peer_live,
            peer_tombstones,
        });
    }

    serde_json::to_string(&SpecInput {
        initial,
        operations,
    })
    .unwrap_or_else(|_| String::from(r#"{"initial":{"live":[],"tombstones":[]},"operations":[]}"#))
}
