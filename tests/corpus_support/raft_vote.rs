use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::raft_vote::{RequestVote, SpecInput, VoterState};

/// Returns boundary and scenario JSON inputs matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"initialState":{"currentTerm":2,"votedFor":null,"lastLogTerm":2,"lastLogIndex":5},"requests":[{"term":1,"candidateId":10,"lastLogTerm":3,"lastLogIndex":1},{"term":2,"candidateId":11,"lastLogTerm":2,"lastLogIndex":5},{"term":2,"candidateId":12,"lastLogTerm":3,"lastLogIndex":9},{"term":2,"candidateId":11,"lastLogTerm":2,"lastLogIndex":5},{"term":3,"candidateId":12,"lastLogTerm":2,"lastLogIndex":4},{"term":3,"candidateId":13,"lastLogTerm":3,"lastLogIndex":1},{"term":3,"candidateId":11,"lastLogTerm":3,"lastLogIndex":2}]}"#,
        ),
        String::from(
            r#"{"initialState":{"currentTerm":4,"votedFor":9,"lastLogTerm":3,"lastLogIndex":100},"requests":[{"term":5,"candidateId":1,"lastLogTerm":4,"lastLogIndex":0}]}"#,
        ),
        String::from(
            r#"{"initialState":{"currentTerm":9007199254740991,"votedFor":7,"lastLogTerm":10,"lastLogIndex":50},"requests":[{"term":9007199254740991,"candidateId":8,"lastLogTerm":99,"lastLogIndex":99},{"term":9007199254740991,"candidateId":7,"lastLogTerm":10,"lastLogIndex":49}]}"#,
        ),
        String::from(
            r#"{"initialState":{"currentTerm":0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}"#,
        ),
    ]
}

/// Returns invalid wire JSON payloads that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"initialState":{"currentTerm":0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[],"extra":1}"#,
        ),
        String::from(
            r#"{"initialState":{"currentTerm":9007199254740992,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}"#,
        ),
        String::from(
            r#"{"initialState":{"currentTerm":0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[{"term":-1,"candidateId":1,"lastLogTerm":0,"lastLogIndex":0}]}"#,
        ),
        String::from(
            r#"{"initialState":{"currentTerm":1.5,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}"#,
        ),
        String::from(
            r#"{"initialState":{"currentTerm":1e1,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}"#,
        ),
        String::from(
            r#"{"initialState":{"currentTerm":-0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}"#,
        ),
        String::from(
            r#"{"initialState":{"currentTerm":0,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}"#,
        ),
    ]
}

/// Deterministically maps arbitrary entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_entropy(entropy);
    let current_term = rng.next_uint();
    let voted_for = if rng.next_bounded(2) == 0 {
        None
    } else {
        Some(rng.next_uint() % 8)
    };
    let last_log_term = rng.next_uint();
    let last_log_index = rng.next_uint();

    let req_count = rng.next_bounded(16);
    let mut requests = Vec::with_capacity(req_count);
    let mut term_cursor = current_term;
    for _ in 0..req_count {
        let term = match rng.next_bounded(5) {
            0 => term_cursor.saturating_sub(1),
            1 | 2 => term_cursor,
            3 => {
                term_cursor = term_cursor.saturating_add(1).min(MAX_SAFE_INT);
                term_cursor
            }
            _ => rng.next_uint(),
        };
        let candidate_id = match rng.next_bounded(5) {
            0..=3 => u64::try_from(rng.next_bounded(5)).unwrap_or(0),
            _ => rng.next_uint(),
        };
        let req_log_term = match rng.next_bounded(4) {
            0 => last_log_term.saturating_sub(1),
            1 => last_log_term,
            2 => last_log_term.saturating_add(1).min(MAX_SAFE_INT),
            _ => rng.next_uint(),
        };
        let req_log_index = match rng.next_bounded(4) {
            0 => last_log_index.saturating_sub(1),
            1 => last_log_index,
            2 => last_log_index.saturating_add(1).min(MAX_SAFE_INT),
            _ => rng.next_uint(),
        };
        requests.push(RequestVote {
            term,
            candidate_id,
            last_log_term: req_log_term,
            last_log_index: req_log_index,
        });
    }

    let input = SpecInput {
        initial_state: VoterState {
            current_term,
            voted_for,
            last_log_term,
            last_log_index,
        },
        requests,
    };
    serde_json::to_string(&input).unwrap_or_default()
}
