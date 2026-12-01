//! Earliest-Deadline-First task scheduler matching `specs/28-edf-scheduler.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Specification slug for the Earliest-Deadline-First task scheduler.
pub const SPEC_SLUG: &str = "edf-scheduler";

/// Ready task descriptor in the EDF scheduler queue.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TaskSpec {
    /// Task identifier used for deterministic equal-deadline tie-breaking.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub task_id: u64,
    /// Task deadline (smaller values have higher scheduling priority).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub deadline: u64,
    /// Remaining execution ticks required (`0` means finished).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub exec_time: u64,
}

/// Contiguous execution slice emitted for a single task during `step_ticks`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ExecSlice {
    /// Executed task identifier.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub task_id: u64,
    /// Deadline of the executed task.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub deadline: u64,
    /// Ticks granted to this task in this slice.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub ran_ticks: u64,
    /// Remaining ticks left on the task after this slice (`0` when finished).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub remaining_after: u64,
    /// Whether the task completed and was dropped from `remaining_tasks`.
    pub finished: bool,
}

/// Top-level input batch for the EDF scheduler.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Ready tasks available at tick `0`.
    pub tasks: Vec<TaskSpec>,
    /// Total discrete tick budget to execute.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub step_ticks: u64,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Execution slices in chronological priority order.
    pub slices: Vec<ExecSlice>,
    /// Task identifiers that finished during `step_ticks`, in completion order.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub completed_task_ids: Vec<u64>,
    /// Active tasks (`exec_time > 0`) still pending after `step_ticks`, sorted by priority.
    pub remaining_tasks: Vec<TaskSpec>,
    /// Total ticks consumed executing tasks (`<= step_ticks`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub ticks_executed: u64,
    /// Unused ticks when all active tasks finished before `step_ticks`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub idle_ticks: u64,
}

fn check_safe_field(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

/// Evaluates an [`SpecInput`] EDF schedule after validating all safe-integer bounds.
///
/// # Errors
///
/// Returns an error string if `step_ticks` or any task field exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    for (idx, task) in input.tasks.iter().enumerate() {
        check_safe_field(&format!("tasks[{idx}].taskId"), task.task_id)?;
        check_safe_field(&format!("tasks[{idx}].deadline"), task.deadline)?;
        check_safe_field(&format!("tasks[{idx}].execTime"), task.exec_time)?;
    }
    check_safe_field("stepTicks", input.step_ticks)?;

    let mut queue: Vec<TaskSpec> = input
        .tasks
        .iter()
        .copied()
        .filter(|t| t.exec_time > 0)
        .collect();
    queue.sort_by_key(|t| (t.deadline, t.task_id));

    if queue.is_empty() {
        return Ok(SpecOutput {
            slices: Vec::new(),
            completed_task_ids: Vec::new(),
            remaining_tasks: Vec::new(),
            ticks_executed: 0,
            idle_ticks: input.step_ticks,
        });
    }

    if input.step_ticks == 0 {
        return Ok(SpecOutput {
            slices: Vec::new(),
            completed_task_ids: Vec::new(),
            remaining_tasks: queue,
            ticks_executed: 0,
            idle_ticks: 0,
        });
    }

    let mut budget = input.step_ticks;
    let mut slices = Vec::new();
    let mut completed_task_ids = Vec::new();
    let mut remaining_tasks = Vec::new();
    let mut ticks_executed = 0_u64;

    let mut idx = 0_usize;
    while idx < queue.len() {
        let task = queue[idx];
        if budget == 0 {
            remaining_tasks.extend_from_slice(&queue[idx..]);
            break;
        }
        if task.exec_time <= budget {
            let ran = task.exec_time;
            budget -= ran;
            ticks_executed += ran;
            completed_task_ids.push(task.task_id);
            slices.push(ExecSlice {
                task_id: task.task_id,
                deadline: task.deadline,
                ran_ticks: ran,
                remaining_after: 0,
                finished: true,
            });
            idx += 1;
        } else {
            let rem = task.exec_time - budget;
            let ran = budget;
            budget = 0;
            ticks_executed += ran;
            slices.push(ExecSlice {
                task_id: task.task_id,
                deadline: task.deadline,
                ran_ticks: ran,
                remaining_after: rem,
                finished: false,
            });
            remaining_tasks.push(TaskSpec {
                task_id: task.task_id,
                deadline: task.deadline,
                exec_time: rem,
            });
            remaining_tasks.extend_from_slice(&queue[idx + 1..]);
            break;
        }
    }

    Ok(SpecOutput {
        slices,
        completed_task_ids,
        remaining_tasks,
        ticks_executed,
        idle_ticks: budget,
    })
}

/// Parses raw JSON strictly (canonical unsigned integers, exact keys) and evaluates it.
///
/// # Errors
///
/// Returns an error string if raw JSON violates integer token rules, contains unknown or missing
/// keys, or has values above [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
