import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "g-counter";

export type CounterOpKind = "increment" | "merge";
export type StepOutcome = "applied" | "rejected";

export interface CounterOp {
  op: CounterOpKind;
  replica: number;
  delta: number;
  peer: number[];
}

export interface CounterStep {
  op: CounterOpKind;
  outcome: StepOutcome;
  state: number[];
  value: number;
}

export interface SpecInput {
  initial: number[];
  operations: CounterOp[];
}

export interface SpecOutput {
  finalState: number[];
  finalValue: number;
  steps: CounterStep[];
  appliedCount: number;
  rejectedCount: number;
}

const TOP_KEYS = ["initial", "operations"] as const;
const OP_KEYS = ["op", "replica", "delta", "peer"] as const;
const VALID_OPS = new Set<string>(["increment", "merge"]);

function validateUintArray(arr: unknown, ctx: string): asserts arr is number[] {
  if (!Array.isArray(arr)) {
    throw new RangeError(`${ctx} must be an array`);
  }
  for (let i = 0; i < arr.length; i += 1) {
    assertSafeUint(`${ctx}[${i}]`, arr[i]);
  }
}

function validateOp(op: unknown, ctx: string): asserts op is CounterOp {
  assertExactKeys(ctx, op, OP_KEYS);
  if (typeof op.op !== "string" || !VALID_OPS.has(op.op)) {
    throw new RangeError(`${ctx}.op must be increment or merge`);
  }
  assertSafeUint(`${ctx}.replica`, op.replica);
  assertSafeUint(`${ctx}.delta`, op.delta);
  validateUintArray(op.peer, `${ctx}.peer`);
}

export function merge(a: readonly number[], b: readonly number[]): number[] {
  const len = Math.max(a.length, b.length);
  const out: number[] = [];
  for (let i = 0; i < len; i += 1) {
    const va = i < a.length ? a[i] : 0;
    const vb = i < b.length ? b[i] : 0;
    out.push(Math.max(va, vb));
  }
  return out;
}

export function value(state: readonly number[]): number {
  let total = 0n;
  const cap = BigInt(MAX_SAFE_INT);
  for (const entry of state) {
    total += BigInt(entry);
    if (total >= cap) {
      return MAX_SAFE_INT;
    }
  }
  return Number(total);
}

export function step(
  state: readonly number[],
  op: CounterOp,
): [number[], CounterStep] {
  if (op.op === "increment") {
    if (op.replica < state.length) {
      const nextState = [...state];
      const sum = BigInt(nextState[op.replica]) + BigInt(op.delta);
      const cap = BigInt(MAX_SAFE_INT);
      nextState[op.replica] = Number(sum < cap ? sum : cap);
      const val = value(nextState);
      return [
        nextState,
        {
          op: op.op,
          outcome: "applied",
          state: [...nextState],
          value: val,
        },
      ];
    }
    const unchanged = [...state];
    const val = value(unchanged);
    return [
      unchanged,
      {
        op: op.op,
        outcome: "rejected",
        state: [...unchanged],
        value: val,
      },
    ];
  }

  const nextState = merge(state, op.peer);
  const val = value(nextState);
  return [
    nextState,
    {
      op: op.op,
      outcome: "applied",
      state: [...nextState],
      value: val,
    },
  ];
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  validateUintArray(input.initial, "initial");
  if (!Array.isArray(input.operations)) {
    throw new RangeError("payload.operations must be an array");
  }
  for (let i = 0; i < input.operations.length; i += 1) {
    validateOp(input.operations[i], `operations[${i}]`);
  }

  let state = [...input.initial];
  const steps: CounterStep[] = [];
  let appliedCount = 0;
  let rejectedCount = 0;

  for (const op of input.operations) {
    const [nextState, record] = step(state, op);
    state = nextState;
    if (record.outcome === "applied") {
      appliedCount += 1;
    } else {
      rejectedCount += 1;
    }
    steps.push(record);
  }

  return {
    finalState: state,
    finalValue: value(state),
    steps,
    appliedCount,
    rejectedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
