use super::EntropyRng;
use bluffproof_specs::specs::vector_clock::{OpKind, Operation, SpecInput};

/// Returns boundary and scenario JSON inputs matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"initialClocks":[[0,0,0],[0,0,0],[0,0,0]],"operations":[{"kind":"tick","nodeA":0,"nodeB":0},{"kind":"tick","nodeA":1,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":1},{"kind":"merge","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":2,"nodeB":2},{"kind":"merge","nodeA":2,"nodeB":1},{"kind":"tick","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":2},{"kind":"compare","nodeA":1,"nodeB":2},{"kind":"tick","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":2}]}"#,
        ),
        String::from(
            r#"{"initialClocks":[[9007199254740991,2,99],[1]],"operations":[{"kind":"tick","nodeA":0,"nodeB":0},{"kind":"tick","nodeA":5,"nodeB":0},{"kind":"merge","nodeA":1,"nodeB":0},{"kind":"tick","nodeA":1,"nodeB":0},{"kind":"compare","nodeA":1,"nodeB":0}]}"#,
        ),
        String::from(
            r#"{"initialClocks":[],"operations":[{"kind":"tick","nodeA":0,"nodeB":0},{"kind":"merge","nodeA":0,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":0}]}"#,
        ),
        String::from(
            r#"{"initialClocks":[[2,5],[7,1]],"operations":[{"kind":"compare","nodeA":0,"nodeB":1},{"kind":"merge","nodeA":0,"nodeB":1},{"kind":"compare","nodeA":0,"nodeB":1},{"kind":"compare","nodeA":1,"nodeB":0}]}"#,
        ),
    ]
}

/// Returns invalid wire JSON payloads that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initialClocks":[[0]],"operations":[],"extra":1}"#),
        String::from(r#"{"initialClocks":[[9007199254740992]],"operations":[]}"#),
        String::from(r#"{"initialClocks":[[-1]],"operations":[]}"#),
        String::from(r#"{"initialClocks":[[1.5]],"operations":[]}"#),
        String::from(r#"{"initialClocks":[[1e1]],"operations":[]}"#),
        String::from(r#"{"initialClocks":[[-0]],"operations":[]}"#),
        String::from(
            r#"{"initialClocks":[[0]],"operations":[{"kind":"tick","nodeA":0,"nodeB":0,"extra":1}]}"#,
        ),
    ]
}

/// Deterministically maps arbitrary entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_entropy(entropy);
    let node_count = rng.next_bounded(6);
    let mut initial_clocks = Vec::with_capacity(node_count);
    for _ in 0..node_count {
        let row_len = if rng.next_bounded(5) == 0 {
            rng.next_bounded(node_count + 3)
        } else {
            node_count
        };
        let mut row = Vec::with_capacity(row_len);
        for _ in 0..row_len {
            row.push(rng.next_safe_uint_cap(32));
        }
        initial_clocks.push(row);
    }

    let op_count = rng.next_bounded(16);
    let mut operations = Vec::with_capacity(op_count);
    let n_u64 = u64::try_from(node_count).unwrap_or(0);
    for _ in 0..op_count {
        let kind = match rng.next_bounded(3) {
            0 => OpKind::Tick,
            1 => OpKind::Merge,
            _ => OpKind::Compare,
        };
        let node_a = if node_count > 0 && rng.next_bounded(6) != 0 {
            u64::try_from(rng.next_bounded(node_count)).unwrap_or(0)
        } else {
            n_u64.saturating_add(u64::try_from(rng.next_bounded(3)).unwrap_or(0))
        };
        let node_b = if node_count > 0 && rng.next_bounded(6) != 0 {
            u64::try_from(rng.next_bounded(node_count)).unwrap_or(0)
        } else {
            n_u64.saturating_add(u64::try_from(rng.next_bounded(3)).unwrap_or(0))
        };
        operations.push(Operation {
            kind,
            node_a,
            node_b,
        });
    }

    let input = SpecInput {
        initial_clocks,
        operations,
    };
    serde_json::to_string(&input).unwrap_or_default()
}
