import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "pn-counter";

export type PnOpKind = "increment" | "decrement" | "merge";
export type StepOutcome = "applied" | "rejected";

export interface PnState {
  p: number[];
  n: number[];
}

export interface PnOp {
  op: PnOpKind;
  replica: number;
  delta: number;
  peer: PnState;
}

export interface PnStep {
  op: PnOpKind;
  outcome: StepOutcome;
  state: PnState;
  posSum: number;
  negSum: number;
  isNegative: boolean;
  magnitude: number;
}

export interface SpecInput {
  initial: PnState;
  operations: PnOp[];
}

export interface SpecOutput {
  finalState: PnState;
  posSum: number;
  negSum: number;
  isNegative: boolean;
  magnitude: number;
  steps: PnStep[];
  appliedCount: number;
  rejectedCount: number;
}

const TOP_KEYS = ["initial", "operations"] as const;
const STATE_KEYS = ["p", "n"] as const;
const OP_KEYS = ["op", "replica", "delta", "peer"] as const;
const VALID_OPS = new Set<string>(["increment", "decrement", "merge"]);

function validateUintArray(arr: unknown, ctx: string): asserts arr is number[] {
  if (!Array.isArray(arr)) {
    throw new RangeError(`${ctx} must be an array`);
  }
  for (let i = 0; i < arr.length; i += 1) {
    assertSafeUint(`${ctx}[${i}]`, arr[i]);
  }
}

function validateState(state: unknown, ctx: string): asserts state is PnState {
  assertExactKeys(ctx, state, STATE_KEYS);
  validateUintArray(state.p, `${ctx}.p`);
  validateUintArray(state.n, `${ctx}.n`);
}

function validateOp(op: unknown, ctx: string): asserts op is PnOp {
  assertExactKeys(ctx, op, OP_KEYS);
  if (typeof op.op !== "string" || !VALID_OPS.has(op.op)) {
    throw new RangeError(`${ctx}.op must be increment, decrement, or merge`);
  }
  assertSafeUint(`${ctx}.replica`, op.replica);
  assertSafeUint(`${ctx}.delta`, op.delta);
  validateState(op.peer, `${ctx}.peer`);
}

export function mergeVec(a: readonly number[], b: readonly number[]): number[] {
  const len = Math.max(a.length, b.length);
  const out: number[] = [];
  for (let i = 0; i < len; i += 1) {
    const va = i < a.length ? a[i] : 0;
    const vb = i < b.length ? b[i] : 0;
    out.push(Math.max(va, vb));
  }
  return out;
}

export function mergeState(a: PnState, b: PnState): PnState {
  return {
    p: mergeVec(a.p, b.p),
    n: mergeVec(a.n, b.n),
  };
}

export function clampedSum(vec: readonly number[]): number {
  let total = 0n;
  const cap = BigInt(MAX_SAFE_INT);
  for (const entry of vec) {
    total += BigInt(entry);
    if (total >= cap) {
      return MAX_SAFE_INT;
    }
  }
  return Number(total);
}

function viewState(state: PnState): {
  posSum: number;
  negSum: number;
  isNegative: boolean;
  magnitude: number;
} {
  const posSum = clampedSum(state.p);
  const negSum = clampedSum(state.n);
  if (negSum > posSum) {
    return {
      posSum,
      negSum,
      isNegative: true,
      magnitude: negSum - posSum,
    };
  }
  return {
    posSum,
    negSum,
    isNegative: false,
    magnitude: posSum - negSum,
  };
}

function incrementVec(
  vec: readonly number[],
  replica: number,
  delta: number,
): [number[], boolean] {
  if (replica < vec.length) {
    const next = [...vec];
    const sum = BigInt(next[replica]) + BigInt(delta);
    const cap = BigInt(MAX_SAFE_INT);
    next[replica] = Number(sum < cap ? sum : cap);
    return [next, true];
  }
  return [[...vec], false];
}

function cloneState(state: PnState): PnState {
  return { p: [...state.p], n: [...state.n] };
}

function makeStep(
  op: PnOpKind,
  outcome: StepOutcome,
  state: PnState,
): PnStep {
  const view = viewState(state);
  return {
    op,
    outcome,
    state: cloneState(state),
    posSum: view.posSum,
    negSum: view.negSum,
    isNegative: view.isNegative,
    magnitude: view.magnitude,
  };
}

export function step(state: PnState, op: PnOp): [PnState, PnStep] {
  if (op.op === "increment") {
    const [nextP, applied] = incrementVec(state.p, op.replica, op.delta);
    const nextState: PnState = { p: nextP, n: [...state.n] };
    return [
      nextState,
      makeStep(op.op, applied ? "applied" : "rejected", nextState),
    ];
  }
  if (op.op === "decrement") {
    const [nextN, applied] = incrementVec(state.n, op.replica, op.delta);
    const nextState: PnState = { p: [...state.p], n: nextN };
    return [
      nextState,
      makeStep(op.op, applied ? "applied" : "rejected", nextState),
    ];
  }
  const nextState = mergeState(state, op.peer);
  return [nextState, makeStep(op.op, "applied", nextState)];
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

  let state = cloneState(input.initial);
  const steps: PnStep[] = [];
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

  const view = viewState(state);
  return {
    finalState: state,
    posSum: view.posSum,
    negSum: view.negSum,
    isNegative: view.isNegative,
    magnitude: view.magnitude,
    steps,
    appliedCount,
    rejectedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
