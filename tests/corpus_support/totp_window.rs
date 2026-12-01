use super::EntropyRng;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::totp_window::{Config, SpecInput, TotpAttempt};

/// Returns boundary and scenario JSON inputs matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":99},"attempts":[{"nowSec":3005,"candidateStep":100},{"nowSec":3015,"candidateStep":100},{"nowSec":3030,"candidateStep":101},{"nowSec":3030,"candidateStep":100},{"nowSec":3030,"candidateStep":103}]}"#,
        ),
        String::from(
            r#"{"config":{"stepSec":30,"windowSteps":2,"lastAcceptedStep":0},"attempts":[{"nowSec":29,"candidateStep":0},{"nowSec":29,"candidateStep":2},{"nowSec":120,"candidateStep":3}]}"#,
        ),
        String::from(
            r#"{"config":{"stepSec":0,"windowSteps":1,"lastAcceptedStep":50},"attempts":[{"nowSec":3000,"candidateStep":100}]}"#,
        ),
        String::from(
            r#"{"config":{"stepSec":1,"windowSteps":5,"lastAcceptedStep":9007199254740989},"attempts":[{"nowSec":9007199254740990,"candidateStep":9007199254740991}]}"#,
        ),
        String::from(
            r#"{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":42},"attempts":[]}"#,
        ),
    ]
}

/// Returns invalid wire JSON payloads that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":0},"attempts":[],"extra":1}"#,
        ),
        String::from(
            r#"{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":9007199254740992},"attempts":[]}"#,
        ),
        String::from(
            r#"{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":0},"attempts":[{"nowSec":-1,"candidateStep":0}]}"#,
        ),
        String::from(
            r#"{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":1.5},"attempts":[]}"#,
        ),
        String::from(
            r#"{"config":{"stepSec":1e1,"windowSteps":1,"lastAcceptedStep":0},"attempts":[]}"#,
        ),
        String::from(
            r#"{"config":{"stepSec":30,"windowSteps":-0,"lastAcceptedStep":0},"attempts":[]}"#,
        ),
        String::from(r#"{"config":{"stepSec":30,"windowSteps":1},"attempts":[]}"#),
    ]
}

/// Deterministically maps arbitrary entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_entropy(entropy);
    let step_sec = match rng.next_bounded(5) {
        0 => 0,
        1 => 1,
        2 | 3 => 30,
        _ => rng.next_uint(),
    };
    let window_steps = match rng.next_bounded(5) {
        0 => 0,
        1 | 2 => u64::try_from(rng.next_bounded(4)).unwrap_or(0),
        _ => rng.next_uint(),
    };
    let last_accepted_step = rng.next_uint();

    let attempt_count = rng.next_bounded(12);
    let mut attempts = Vec::with_capacity(attempt_count);
    let mut now_cursor = if step_sec == 0 {
        rng.next_uint()
    } else {
        let base_step = last_accepted_step.min(1_000_000);
        base_step.saturating_mul(step_sec).min(MAX_SAFE_INT)
    };

    for _ in 0..attempt_count {
        let now_sec = match rng.next_bounded(4) {
            0 => now_cursor,
            1 => {
                now_cursor = now_cursor
                    .saturating_add(step_sec.min(120))
                    .min(MAX_SAFE_INT);
                now_cursor
            }
            2 => now_cursor.saturating_sub(step_sec.min(60)),
            _ => rng.next_uint(),
        };
        let cur_step = now_sec.checked_div(step_sec).unwrap_or(0);
        let candidate_step = match rng.next_bounded(6) {
            0 => cur_step.saturating_sub(window_steps.min(10)),
            1 => cur_step,
            2 => cur_step.saturating_add(1).min(MAX_SAFE_INT),
            3 => cur_step
                .saturating_add(window_steps.min(10))
                .min(MAX_SAFE_INT),
            4 => cur_step
                .saturating_add(window_steps.min(10))
                .saturating_add(1)
                .min(MAX_SAFE_INT),
            _ => rng.next_uint(),
        };
        attempts.push(TotpAttempt {
            now_sec,
            candidate_step,
        });
    }

    let input = SpecInput {
        config: Config {
            step_sec,
            window_steps,
            last_accepted_step,
        },
        attempts,
    };
    serde_json::to_string(&input).unwrap_or_default()
}
