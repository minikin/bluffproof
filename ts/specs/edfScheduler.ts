import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "edf-scheduler";

export interface TaskSpec {
  taskId: number;
  deadline: number;
  execTime: number;
}

export interface ExecSlice {
  taskId: number;
  deadline: number;
  ranTicks: number;
  remainingAfter: number;
  finished: boolean;
}

export interface SpecInput {
  tasks: TaskSpec[];
  stepTicks: number;
}

export interface SpecOutput {
  slices: ExecSlice[];
  completedTaskIds: number[];
  remainingTasks: TaskSpec[];
  ticksExecuted: number;
  idleTicks: number;
}

const TOP_KEYS = ["tasks", "stepTicks"] as const;
const TASK_KEYS = ["taskId", "deadline", "execTime"] as const;

function validateTask(task: unknown, ctx: string): asserts task is TaskSpec {
  assertExactKeys(ctx, task, TASK_KEYS);
  assertSafeUint(`${ctx}.taskId`, task.taskId);
  assertSafeUint(`${ctx}.deadline`, task.deadline);
  assertSafeUint(`${ctx}.execTime`, task.execTime);
}

function cmpTask(a: TaskSpec, b: TaskSpec): number {
  if (a.deadline !== b.deadline) {
    return a.deadline < b.deadline ? -1 : 1;
  }
  if (a.taskId !== b.taskId) {
    return a.taskId < b.taskId ? -1 : 1;
  }
  return 0;
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  if (!Array.isArray(input.tasks)) {
    throw new RangeError("payload.tasks must be an array");
  }
  for (let i = 0; i < input.tasks.length; i += 1) {
    validateTask(input.tasks[i], `tasks[${i}]`);
  }
  assertSafeUint("payload.stepTicks", input.stepTicks);

  const queue = input.tasks
    .filter((t) => t.execTime > 0)
    .map((t) => ({ ...t }))
    .sort(cmpTask);

  if (queue.length === 0) {
    return {
      slices: [],
      completedTaskIds: [],
      remainingTasks: [],
      ticksExecuted: 0,
      idleTicks: input.stepTicks,
    };
  }

  if (input.stepTicks === 0) {
    return {
      slices: [],
      completedTaskIds: [],
      remainingTasks: queue,
      ticksExecuted: 0,
      idleTicks: 0,
    };
  }

  let budget = input.stepTicks;
  const slices: ExecSlice[] = [];
  const completedTaskIds: number[] = [];
  const remainingTasks: TaskSpec[] = [];
  let ticksExecuted = 0;

  for (let i = 0; i < queue.length; i += 1) {
    const task = queue[i];
    if (budget === 0) {
      remainingTasks.push(...queue.slice(i));
      break;
    }
    if (task.execTime <= budget) {
      const ran = task.execTime;
      budget -= ran;
      ticksExecuted += ran;
      completedTaskIds.push(task.taskId);
      slices.push({
        taskId: task.taskId,
        deadline: task.deadline,
        ranTicks: ran,
        remainingAfter: 0,
        finished: true,
      });
    } else {
      const rem = task.execTime - budget;
      const ran = budget;
      budget = 0;
      ticksExecuted += ran;
      slices.push({
        taskId: task.taskId,
        deadline: task.deadline,
        ranTicks: ran,
        remainingAfter: rem,
        finished: false,
      });
      remainingTasks.push({
        taskId: task.taskId,
        deadline: task.deadline,
        execTime: rem,
      });
      remainingTasks.push(...queue.slice(i + 1));
      break;
    }
  }

  return {
    slices,
    completedTaskIds,
    remainingTasks,
    ticksExecuted,
    idleTicks: budget,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
