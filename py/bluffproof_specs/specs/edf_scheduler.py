from __future__ import annotations

from dataclasses import dataclass

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "edf-scheduler"

_TOP_KEYS = frozenset({"tasks", "stepTicks"})
_TASK_KEYS = frozenset({"taskId", "deadline", "execTime"})

@dataclass(frozen=True, slots=True)
class TaskSpec:
    task_id: int
    deadline: int
    exec_time: int

def _task_to_dict(task: TaskSpec) -> dict[str, int]:
    return {
        "taskId": task.task_id,
        "deadline": task.deadline,
        "execTime": task.exec_time,
    }

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    tasks_raw = top["tasks"]
    if not isinstance(tasks_raw, list):
        raise ValueError("tasks must be a list")
    step_ticks = require_safe_uint("payload.stepTicks", top["stepTicks"])

    tasks: list[TaskSpec] = []
    for idx, item in enumerate(tasks_raw):
        item_dict = check_dict_keys(item, _TASK_KEYS, f"tasks[{idx}]")
        tasks.append(
            TaskSpec(
                task_id=require_safe_uint(f"tasks[{idx}].taskId", item_dict["taskId"]),
                deadline=require_safe_uint(f"tasks[{idx}].deadline", item_dict["deadline"]),
                exec_time=require_safe_uint(f"tasks[{idx}].execTime", item_dict["execTime"]),
            )
        )

    queue = sorted((t for t in tasks if t.exec_time > 0), key=lambda t: (t.deadline, t.task_id))

    if not queue:
        return {
            "slices": [],
            "completedTaskIds": [],
            "remainingTasks": [],
            "ticksExecuted": 0,
            "idleTicks": step_ticks,
        }

    if step_ticks == 0:
        return {
            "slices": [],
            "completedTaskIds": [],
            "remainingTasks": [_task_to_dict(t) for t in queue],
            "ticksExecuted": 0,
            "idleTicks": 0,
        }

    budget = step_ticks
    slices: list[dict[str, object]] = []
    completed_task_ids: list[int] = []
    remaining_tasks: list[TaskSpec] = []
    ticks_executed = 0

    for idx, task in enumerate(queue):
        if budget == 0:
            remaining_tasks.extend(queue[idx:])
            break
        if task.exec_time <= budget:
            ran = task.exec_time
            budget -= ran
            ticks_executed += ran
            completed_task_ids.append(task.task_id)
            slices.append(
                {
                    "taskId": task.task_id,
                    "deadline": task.deadline,
                    "ranTicks": ran,
                    "remainingAfter": 0,
                    "finished": True,
                }
            )
        else:
            rem = task.exec_time - budget
            ran = budget
            budget = 0
            ticks_executed += ran
            slices.append(
                {
                    "taskId": task.task_id,
                    "deadline": task.deadline,
                    "ranTicks": ran,
                    "remainingAfter": rem,
                    "finished": False,
                }
            )
            remaining_tasks.append(TaskSpec(task_id=task.task_id, deadline=task.deadline, exec_time=rem))
            remaining_tasks.extend(queue[idx + 1 :])
            break

    return {
        "slices": slices,
        "completedTaskIds": completed_task_ids,
        "remainingTasks": [_task_to_dict(t) for t in remaining_tasks],
        "ticksExecuted": ticks_executed,
        "idleTicks": budget,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
