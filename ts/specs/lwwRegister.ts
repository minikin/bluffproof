import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "lww-register";

export type LwwOpKind = "write" | "merge";
export type StepOutcome = "applied" | "ignored";

export interface RegisterState {
  value: number;
  timestamp: number;
  nodeId: number;
}

export interface LwwOp {
  op: LwwOpKind;
  value: number;
  timestamp: number;
  nodeId: number;
}

export interface LwwStep {
  op: LwwOpKind;
  outcome: StepOutcome;
  state: RegisterState;
}

export interface SpecInput {
  initial: RegisterState;
  operations: LwwOp[];
}

export interface SpecOutput {
  finalState: RegisterState;
  steps: LwwStep[];
  appliedCount: number;
  ignoredCount: number;
}

const TOP_KEYS = ["initial", "operations"] as const;
const STATE_KEYS = ["value", "timestamp", "nodeId"] as const;
const OP_KEYS = ["op", "value", "timestamp", "nodeId"] as const;
const VALID_OPS = new Set<string>(["write", "merge"]);

function validateState(
  state: unknown,
  ctx: string,
): asserts state is RegisterState {
  assertExactKeys(ctx, state, STATE_KEYS);
  assertSafeUint(`${ctx}.value`, state.value);
  assertSafeUint(`${ctx}.timestamp`, state.timestamp);
  assertSafeUint(`${ctx}.nodeId`, state.nodeId);
}

function validateOp(op: unknown, ctx: string): asserts op is LwwOp {
  assertExactKeys(ctx, op, OP_KEYS);
  if (typeof op.op !== "string" || !VALID_OPS.has(op.op)) {
    throw new RangeError(`${ctx}.op must be write or merge`);
  }
  assertSafeUint(`${ctx}.value`, op.value);
  assertSafeUint(`${ctx}.timestamp`, op.timestamp);
  assertSafeUint(`${ctx}.nodeId`, op.nodeId);
}

export function rankGt(a: RegisterState, b: RegisterState): boolean {
  if (a.timestamp !== b.timestamp) {
    return a.timestamp > b.timestamp;
  }
  if (a.nodeId !== b.nodeId) {
    return a.nodeId > b.nodeId;
  }
  return a.value > b.value;
}

export function merge(a: RegisterState, b: RegisterState): RegisterState {
  return rankGt(b, a) ? { ...b } : { ...a };
}

export function step(
  state: RegisterState,
  op: LwwOp,
): [RegisterState, LwwStep] {
  const candidate: RegisterState = {
    value: op.value,
    timestamp: op.timestamp,
    nodeId: op.nodeId,
  };
  if (rankGt(candidate, state)) {
    return [
      candidate,
      {
        op: op.op,
        outcome: "applied",
        state: { ...candidate },
      },
    ];
  }
  return [
    { ...state },
    {
      op: op.op,
      outcome: "ignored",
      state: { ...state },
    },
  ];
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  validateState(input.initial, "initial");
  if (!Array.isArray(input.operations)) {
    throw new RangeError("payload.operations must be an array");
  }
  for (let i = 0; i < input.operations.length; i += 1) {
    validateOp(input.operations[i], `operations[${i}]`);
  }

  let state: RegisterState = { ...input.initial };
  const steps: LwwStep[] = [];
  let appliedCount = 0;
  let ignoredCount = 0;

  for (const op of input.operations) {
    const [nextState, record] = step(state, op);
    state = nextState;
    if (record.outcome === "applied") {
      appliedCount += 1;
    } else {
      ignoredCount += 1;
    }
    steps.push(record);
  }

  return {
    finalState: state,
    steps,
    appliedCount,
    ignoredCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
