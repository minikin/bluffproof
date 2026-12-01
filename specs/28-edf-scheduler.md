# Spec 28: Earliest-Deadline-First Task Scheduler

**Status:** Implemented
**Module:** `formal/Specs/EdfScheduler.lean`, `src/specs/edf_scheduler.rs`, `ts/specs/edfScheduler.ts`, `py/bluffproof_specs/specs/edf_scheduler.py`.

## Context

Earliest-Deadline-First scheduling sorts active tasks (`execTime > 0`) by ascending `(deadline, taskId)` and runs them against a tick budget `stepTicks`. Tasks consume ticks sequentially until completion or budget exhaustion while preserving tick and work conservation.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `TaskSpec`: `{ "taskId": uint, "deadline": uint, "execTime": uint }`
- `ExecSlice`: `{ "taskId": uint, "deadline": uint, "ranTicks": uint, "remainingAfter": uint, "finished": bool }`
- `SpecInput`: `{ "tasks": TaskSpec[], "stepTicks": uint }`
- `SpecOutput`: `{ "slices": ExecSlice[], "completedTaskIds": uint[], "remainingTasks": TaskSpec[], "ticksExecuted": uint, "idleTicks": uint }`

## Rules

- **Rule 1 (Filtering and priority order):** Drop tasks with `execTime == 0` first. Sort remaining active tasks (`execTime > 0`) stably by ascending `(deadline, taskId)`.
- **Rule 2 (Zero budget and empty queue):** When `stepTicks == 0`, emit empty `slices` and `completedTaskIds` with `ticksExecuted = 0` and `idleTicks = 0`, keeping sorted active tasks in `remainingTasks`. When the active queue is empty, return empty arrays with `ticksExecuted = 0` and `idleTicks = stepTicks`.
- **Rule 3 (Full slice execution):** While `budget > 0` on head task `t`, allocate `ran = min(budget, t.execTime)`. When `t.execTime <= budget`, emit a slice with `remainingAfter = 0`, `finished = true`, append `t.taskId` to `completedTaskIds`, drop `t`, and continue with `budget - ran`.
- **Rule 4 (Partial slice):** When `budget < t.execTime`, set `rem = t.execTime - budget` and emit a slice with `ranTicks = budget`, `remainingAfter = rem`, and `finished = false`. Keep `{ taskId: t.taskId, deadline: t.deadline, execTime: rem }` at the head of `remainingTasks`.
- **Rule 5 (Conservation and queue invariant):** `ticksExecuted + idleTicks == stepTicks`, `sum(remainingTasks.execTime) + ticksExecuted == sum(input.tasks.execTime)`, and every entry in `remainingTasks` keeps `execTime > 0` in sorted `(deadline, taskId)` order.

## Acceptance tests

### Scenario: Deadline sort, taskId tie-break, zero-work drop, and partial execution

```text
Given stepTicks = 7 and tasks:
      1. { taskId: 20, deadline: 10, execTime: 3 }
      2. { taskId: 10, deadline: 5, execTime: 2 }
      3. { taskId: 5, deadline: 10, execTime: 4 }
      4. { taskId: 99, deadline: 1, execTime: 0 }
Then  task 99 is dropped
And   order is [task 10 (d=5, e=2), task 5 (d=10, e=4), task 20 (d=10, e=3)]
And   task 10 finishes in 2 ticks, task 5 finishes in 4 ticks, task 20 takes 1 tick with 2 left
And   completedTaskIds = [10, 5], remainingTasks = [{ taskId: 20, deadline: 10, execTime: 2 }]
And   ticksExecuted = 7, idleTicks = 0
```

### Scenario: Idle ticks remaining after queue drains

```text
Given stepTicks = 10, tasks = [{ taskId: 3, deadline: 4, execTime: 3 }]
Then  task 3 finishes in 3 ticks
And   completedTaskIds = [3], remainingTasks = [], ticksExecuted = 3, idleTicks = 7
```
