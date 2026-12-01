use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::smooth_wrr::{NodeWeight, RouteRequest, SpecInput};

/// Returns representative valid boundary JSON payloads matching the specification traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"nodes":[{"nodeId":10,"weight":5},{"nodeId":20,"weight":1},{"nodeId":30,"weight":1}],"requests":[{"requestId":1},{"requestId":2},{"requestId":3},{"requestId":4},{"requestId":5},{"requestId":6},{"requestId":7}]}"#,
        ),
        String::from(
            r#"{"nodes":[{"nodeId":1,"weight":3},{"nodeId":2,"weight":0}],"requests":[{"requestId":1}]}"#,
        ),
        String::from(
            r#"{"nodes":[{"nodeId":101,"weight":9007199254740991},{"nodeId":102,"weight":9007199254740991}],"requests":[{"requestId":9}]}"#,
        ),
        String::from(r#"{"nodes":[],"requests":[{"requestId":1}]}"#),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"nodes":[],"requests":[],"extra":1}"#),
        String::from(r#"{"nodes":[{"nodeId":1,"weight":9007199254740992}],"requests":[]}"#),
        String::from(r#"{"nodes":[{"nodeId":1,"weight":-1}],"requests":[]}"#),
        String::from(r#"{"nodes":[{"nodeId":1,"weight":1.5}],"requests":[]}"#),
        String::from(r#"{"nodes":[{"nodeId":1e1,"weight":1}],"requests":[{"requestId":-0}]}"#),
    ]
}

fn pick_safe_uint(word: u64) -> u64 {
    match word % 7 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3 => MAX_SAFE_INT - 1,
        4..=5 => 1 + (word % 20),
        _ => (word >> 11) % (MAX_SAFE_INT + 1),
    }
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let node_count = usize::try_from(next_word(entropy, 0, 3) % 6).unwrap_or(0);
    let mut nodes = Vec::with_capacity(node_count);
    for i in 0..node_count {
        let base = 1 + i * 2;
        let node_id = pick_safe_uint(next_word(entropy, base, u64::try_from(i + 1).unwrap_or(1)));
        let w_raw = next_word(entropy, base + 1, 1);
        let weight = match w_raw % 8 {
            0 => 0,
            1..=5 => 1 + (w_raw % 10),
            6 => MAX_SAFE_INT,
            _ => pick_safe_uint(w_raw),
        };
        nodes.push(NodeWeight { node_id, weight });
    }

    let req_count = usize::try_from(next_word(entropy, 16, 6) % 20).unwrap_or(0);
    let mut requests = Vec::with_capacity(req_count);
    for i in 0..req_count {
        let request_id = pick_safe_uint(next_word(entropy, 17 + i, u64::try_from(i).unwrap_or(0)));
        requests.push(RouteRequest { request_id });
    }

    serde_json::to_string(&SpecInput { nodes, requests })
        .unwrap_or_else(|_| String::from(r#"{"nodes":[],"requests":[]}"#))
}
