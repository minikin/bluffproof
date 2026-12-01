use super::next_word;
use bluffproof_specs::MAX_SAFE_INT;
use bluffproof_specs::specs::edf_scheduler::{SpecInput, TaskSpec};

/// Returns representative valid boundary JSON payloads matching the specification traces.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"tasks":[{"taskId":20,"deadline":10,"execTime":3},{"taskId":10,"deadline":5,"execTime":2},{"taskId":5,"deadline":10,"execTime":4},{"taskId":99,"deadline":1,"execTime":0}],"stepTicks":7}"#,
        ),
        String::from(r#"{"tasks":[{"taskId":3,"deadline":4,"execTime":3}],"stepTicks":10}"#),
        String::from(
            r#"{"tasks":[{"taskId":8,"deadline":2,"execTime":5},{"taskId":2,"deadline":2,"execTime":0}],"stepTicks":0}"#,
        ),
        String::from(
            r#"{"tasks":[{"taskId":1,"deadline":9007199254740991,"execTime":9007199254740991}],"stepTicks":9007199254740990}"#,
        ),
        String::from(r#"{"tasks":[],"stepTicks":5}"#),
    ]
}

/// Returns invalid JSON payloads that must be rejected across all wire validators.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"tasks":[],"stepTicks":5,"extra":1}"#),
        String::from(
            r#"{"tasks":[{"taskId":1,"deadline":2,"execTime":9007199254740992}],"stepTicks":1}"#,
        ),
        String::from(r#"{"tasks":[{"taskId":1,"deadline":-1,"execTime":2}],"stepTicks":1}"#),
        String::from(r#"{"tasks":[],"stepTicks":1.5}"#),
        String::from(r#"{"tasks":[{"taskId":1e1,"deadline":1,"execTime":1}],"stepTicks":-0}"#),
    ]
}

fn pick_safe_uint(word: u64) -> u64 {
    match word % 7 {
        0 => 0,
        1 => 1,
        2 => MAX_SAFE_INT,
        3 => MAX_SAFE_INT - 1,
        4..=5 => word % 25,
        _ => (word >> 11) % (MAX_SAFE_INT + 1),
    }
}

/// Deterministically maps arbitrary `u64` entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let n_tasks = usize::try_from(next_word(entropy, 0, 4) % 10).unwrap_or(0);
    let mut tasks = Vec::with_capacity(n_tasks);
    for i in 0..n_tasks {
        let base = 1 + i * 3;
        let task_id = match next_word(entropy, base, u64::try_from(i).unwrap_or(0)) % 5 {
            0..=3 => next_word(entropy, base, 0) % 10,
            _ => pick_safe_uint(next_word(entropy, base, 0)),
        };
        let deadline = match next_word(entropy, base + 1, 1) % 5 {
            0..=3 => next_word(entropy, base + 1, 1) % 15,
            _ => pick_safe_uint(next_word(entropy, base + 1, 1)),
        };
        let exec_time = match next_word(entropy, base + 2, 1) % 6 {
            0 => 0,
            1..=4 => 1 + (next_word(entropy, base + 2, 1) % 15),
            _ => pick_safe_uint(next_word(entropy, base + 2, 1)),
        };
        tasks.push(TaskSpec {
            task_id,
            deadline,
            exec_time,
        });
    }

    let w_ticks = next_word(entropy, 40, 10);
    let step_ticks = match w_ticks % 6 {
        0 => 0,
        1..=4 => w_ticks % 40,
        _ => pick_safe_uint(w_ticks),
    };

    serde_json::to_string(&SpecInput { tasks, step_ticks })
        .unwrap_or_else(|_| String::from(r#"{"tasks":[],"stepTicks":0}"#))
}
