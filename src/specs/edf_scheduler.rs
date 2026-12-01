//! Earliest-Deadline-First task scheduler matching `specs/28-edf-scheduler.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "edf-scheduler";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TaskSpec {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub task_id: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub deadline: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub exec_time: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ExecSlice {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub task_id: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub deadline: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub ran_ticks: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub remaining_after: u64,
    pub finished: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub tasks: Vec<TaskSpec>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub step_ticks: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub slices: Vec<ExecSlice>,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub completed_task_ids: Vec<u64>,
    pub remaining_tasks: Vec<TaskSpec>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub ticks_executed: u64,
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

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
