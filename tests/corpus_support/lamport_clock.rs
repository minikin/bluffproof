use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::lamport_clock::{ClockEvent, EventKind, SpecInput};

/// Returns canonical boundary [`SpecInput`] JSON strings matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"initialClocks":[0,5,2],"events":[{"nodeIdx":0,"kind":"local","remoteClock":99},{"nodeIdx":0,"kind":"send","remoteClock":40},{"nodeIdx":1,"kind":"recv","remoteClock":2},{"nodeIdx":2,"kind":"recv","remoteClock":10}]}"#,
        ),
        format!(
            r#"{{"initialClocks":[{MAX_SAFE_INT},3],"events":[{{"nodeIdx":0,"kind":"local","remoteClock":0}},{{"nodeIdx":1,"kind":"recv","remoteClock":{MAX_SAFE_INT}}},{{"nodeIdx":2,"kind":"send","remoteClock":0}}]}}"#
        ),
        String::from(
            r#"{"initialClocks":[],"events":[{"nodeIdx":0,"kind":"local","remoteClock":0}]}"#,
        ),
        format!(
            r#"{{"initialClocks":[0,{MAX_SAFE_INT}],"events":[{{"nodeIdx":0,"kind":"recv","remoteClock":{MAX_SAFE_INT_MINUS_1}}}]}}"#,
            MAX_SAFE_INT_MINUS_1 = MAX_SAFE_INT - 1
        ),
    ]
}

/// Returns malformed or out-of-contract JSON wire strings that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initialClocks":[],"events":[],"extra":1}"#),
        String::from(r#"{"initialClocks":[9007199254740992],"events":[]}"#),
        String::from(r#"{"initialClocks":[-1],"events":[]}"#),
        String::from(
            r#"{"initialClocks":[0],"events":[{"nodeIdx":0,"kind":"local","remoteClock":1.5}]}"#,
        ),
        String::from(
            r#"{"initialClocks":[0],"events":[{"nodeIdx":0,"kind":"local","remoteClock":1e1}]}"#,
        ),
        String::from(
            r#"{"initialClocks":[0],"events":[{"nodeIdx":0,"kind":"local","remoteClock":-0}]}"#,
        ),
    ]
}

fn pick_clock(rng: &mut EntropyRng) -> u64 {
    match rng.next_u64() % 6 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3 => MAX_SAFE_INT - 1,
        4 => rng.next_u64() % 100,
        _ => rng.next_u64() & MAX_SAFE_INT,
    }
}

/// Deterministically generates a valid [`SpecInput`] JSON string from arbitrary `u64` entropy.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_slice(entropy);
    let node_count = usize::try_from(rng.next_u64() % 6).unwrap_or(0);
    let event_len = usize::try_from(rng.next_u64() % 10).unwrap_or(0);

    let initial_clocks: Vec<u64> = (0..node_count).map(|_| pick_clock(&mut rng)).collect();
    let mut events = Vec::with_capacity(event_len);
    for _ in 0..event_len {
        let kind = match rng.next_u64() % 3 {
            0 => EventKind::Local,
            1 => EventKind::Send,
            _ => EventKind::Recv,
        };
        let node_idx = if node_count == 0 {
            rng.next_u64() % 3
        } else if rng.next_u64().is_multiple_of(8) {
            u64::try_from(node_count).unwrap_or(0)
        } else {
            rng.next_u64() % u64::try_from(node_count).unwrap_or(1)
        };
        events.push(ClockEvent {
            node_idx,
            kind,
            remote_clock: pick_clock(&mut rng),
        });
    }

    let input = SpecInput {
        initial_clocks,
        events,
    };
    serde_json::to_string(&input).unwrap_or_else(|_| String::from("{}"))
}
