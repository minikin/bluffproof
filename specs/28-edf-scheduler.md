# Spec 28: Earliest-Deadline-First Task Scheduler

**Status:** Draft
**Target Languages:** Lean 4, Rust, TypeScript, Python
**Wire Contract:** Strict JSON with unsigned safe integers (`0 .. 9007199254740991`)

## Context

Earliest-Deadline-First (EDF) scheduling executes ready tasks by prioritizing the smallest deadline first and breaking equal-deadline ties by lowest `taskId`. Given a static list of ready tasks and a tick budget `stepTicks`, every implementation in Lean 4, Rust, TypeScript, and Python must compute identical execution slices, completed task IDs, remaining active tasks, and tick accounting in linear time over the task list.

## Wire Contract

All wire numbers are canonical unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`), and all JSON object keys use `camelCase`:

- `TaskSpec`: `{ "taskId": uint, "deadline": uint, "execTime": uint }`
- `ExecSlice`: `{ "taskId": uint, "deadline": uint, "ranTicks": uint, "remainingAfter": uint, "finished": bool }`
- `SpecInput`: `{ "tasks": TaskSpec[], "stepTicks": uint }`
- `SpecOutput`: `{ "slices": ExecSlice[], "completedTaskIds": uint[], "remainingTasks": TaskSpec[], "ticksExecuted": uint, "idleTicks": uint }`

## Rules

- **Rule 1 (Finished task filtering and priority order):** Drop tasks with `execTime == 0` before allocating ticks. Order the remaining active tasks (`execTime > 0`) stably by ascending `(deadline, taskId)`, preserving input order when both `deadline` and `taskId` match.
- **Rule 2 (Zero budget and empty queue):** If `stepTicks == 0`, return `slices = []` and `completedTaskIds = []`. Set `ticksExecuted = 0`, `idleTicks = 0`, and `remainingTasks` to the sorted active tasks. If the active queue is empty, return empty `slices`, `completedTaskIds`, and `remainingTasks` with `ticksExecuted = 0` and `idleTicks = stepTicks`.
- **Rule 3 (Earliest-deadline execution slice):** While `budget > 0` and the active queue is non-empty with head task `t`, allocate `ran = min(budget, t.execTime)` ticks to `t`. If `t.execTime <= budget`, record a finished slice with `remainingAfter = 0` and `finished = true`. Then append `t.taskId` to `completedTaskIds`, drop `t`, and continue on the tail with `budget - ran`.
- **Rule 4 (Partial execution and remaining queue):** If `budget < t.execTime`, decrement `t.execTime` to `rem = t.execTime - budget` and emit a slice with `ranTicks = budget`, `remainingAfter = rem`, and `finished = false`. Keep `{ taskId: t.taskId, deadline: t.deadline, execTime: rem }` at the head of `remainingTasks`.
- **Rule 5 (Tick and work conservation):** Every evaluation satisfies `ticksExecuted + idleTicks == stepTicks`. Total remaining work satisfies `sum(remainingTasks.execTime) + ticksExecuted == sum(input.tasks.execTime)`.
- **Rule 6 (Remaining queue invariant):** Every task in `remainingTasks` satisfies `execTime > 0`, and `remainingTasks` stays sorted in ascending `(deadline, taskId)` priority order.

## Acceptance Scenarios

### Scenario 1: Deadline ordering, taskId tie-breaking, and partial execution

- **Given** `stepTicks = 7` and `tasks`:
  1. `{ taskId: 20, deadline: 10, execTime: 3 }`
  2. `{ taskId: 10, deadline: 5, execTime: 2 }`
  3. `{ taskId: 5, deadline: 10, execTime: 4 }`
  4. `{ taskId: 99, deadline: 1, execTime: 0 }`
- **Then**:
  - Task `99` (`execTime = 0`) is dropped immediately.
  - Priority order is `[task 10 (d=5, e=2), task 5 (d=10, e=4), task 20 (d=10, e=3)]`.
  - Task `10` runs `2` ticks and finishes, task `5` runs `4` ticks and finishes, and task `20` runs `1` tick with `2` ticks remaining.
  - Output has `completedTaskIds = [10, 5]`, `remainingTasks = [{ taskId: 20, deadline: 10, execTime: 2 }]`, `ticksExecuted = 7`, and `idleTicks = 0`.

### Scenario 2: Idle budget after draining all tasks

- **Given** `stepTicks = 10` and `tasks = [{ taskId: 3, deadline: 4, execTime: 3 }]`.
- **Then** task `3` finishes in `3` ticks, `completedTaskIds = [3]`, `remainingTasks = []`, `ticksExecuted = 3`, and `idleTicks = 7`.
