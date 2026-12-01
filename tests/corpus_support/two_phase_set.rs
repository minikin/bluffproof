use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::two_phase_set::{SetOp, SetOpKind, SpecInput, TwoPhaseState};

/// Returns representative valid boundary JSON payloads matching the specification traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initial":{"addSet":[5,2,5,1],"removeSet":[2,9]},"operations":[]}"#),
        String::from(
            r#"{"initial":{"addSet":[10],"removeSet":[]},"operations":[{"op":"add","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"lookup","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"remove","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"add","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"lookup","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"merge","element":20,"peer":{"addSet":[20,30],"removeSet":[10]}},{"op":"lookup","element":30,"peer":{"addSet":[],"removeSet":[]}}]}"#,
        ),
        String::from(
            r#"{"initial":{"addSet":[],"removeSet":[]},"operations":[{"op":"remove","element":7,"peer":{"addSet":[],"removeSet":[]}},{"op":"add","element":7,"peer":{"addSet":[],"removeSet":[]}},{"op":"lookup","element":7,"peer":{"addSet":[],"removeSet":[]}},{"op":"add","element":3,"peer":{"addSet":[],"removeSet":[]}}]}"#,
        ),
        String::from(
            r#"{"initial":{"addSet":[9007199254740991,0],"removeSet":[]},"operations":[{"op":"lookup","element":9007199254740991,"peer":{"addSet":[],"removeSet":[]}},{"op":"merge","element":9007199254740991,"peer":{"addSet":[1],"removeSet":[9007199254740991]}},{"op":"lookup","element":9007199254740991,"peer":{"addSet":[],"removeSet":[]}}]}"#,
        ),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initial":{"addSet":[1],"removeSet":[]},"operations":[],"extra":1}"#),
        String::from(r#"{"initial":{"addSet":[9007199254740992],"removeSet":[]},"operations":[]}"#),
        String::from(
            r#"{"initial":{"addSet":[1],"removeSet":[]},"operations":[{"op":"add","element":-1,"peer":{"addSet":[],"removeSet":[]}}]}"#,
        ),
        String::from(r#"{"initial":{"addSet":[1.5],"removeSet":[]},"operations":[]}"#),
        String::from(
            r#"{"initial":{"addSet":[0],"removeSet":[]},"operations":[{"op":"lookup","element":1e1,"peer":{"addSet":[],"removeSet":[-0]}}]}"#,
        ),
    ]
}

fn pick_element(word: u64) -> u64 {
    match word % 8 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3..=6 => word % 16,
        _ => (word >> 11) % (MAX_SAFE_INT + 1),
    }
}

fn gen_vec(entropy: &[u64], offset: usize) -> Vec<u64> {
    let len = usize::try_from(next_word(entropy, offset, 2) % 6).unwrap_or(0);
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        out.push(pick_element(next_word(entropy, offset + 1 + i, 0)));
    }
    out
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let initial = TwoPhaseState {
        add_set: gen_vec(entropy, 0),
        remove_set: gen_vec(entropy, 7),
    };

    let op_count = usize::try_from(next_word(entropy, 14, 4) % 18).unwrap_or(0);
    let mut operations = Vec::with_capacity(op_count);
    for i in 0..op_count {
        let base = 15 + i * 16;
        let op = match next_word(entropy, base, u64::try_from(i).unwrap_or(0)) % 4 {
            0 => SetOpKind::Add,
            1 => SetOpKind::Remove,
            2 => SetOpKind::Lookup,
            _ => SetOpKind::Merge,
        };
        let element = pick_element(next_word(entropy, base + 1, 1));
        let peer = TwoPhaseState {
            add_set: gen_vec(entropy, base + 2),
            remove_set: gen_vec(entropy, base + 9),
        };
        operations.push(SetOp { op, element, peer });
    }

    serde_json::to_string(&SpecInput {
        initial,
        operations,
    })
    .unwrap_or_else(|_| String::from(r#"{"initial":{"addSet":[],"removeSet":[]},"operations":[]}"#))
}
