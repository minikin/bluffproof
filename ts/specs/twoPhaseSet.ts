import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "two-phase-set";

export type SetOpKind = "add" | "remove" | "lookup" | "merge";

export interface TwoPhaseState {
  addSet: number[];
  removeSet: number[];
}

export interface SetOp {
  op: SetOpKind;
  element: number;
  peer: TwoPhaseState;
}

export interface SetStep {
  op: SetOpKind;
  element: number;
  present: boolean;
  activeCount: number;
  state: TwoPhaseState;
}

export interface SpecInput {
  initial: TwoPhaseState;
  operations: SetOp[];
}

export interface SpecOutput {
  finalState: TwoPhaseState;
  elements: number[];
  size: number;
  steps: SetStep[];
  addCount: number;
  removeCount: number;
  lookupTrueCount: number;
  lookupFalseCount: number;
  mergeCount: number;
}

const TOP_KEYS = ["initial", "operations"] as const;
const STATE_KEYS = ["addSet", "removeSet"] as const;
const OP_KEYS = ["op", "element", "peer"] as const;
const VALID_OPS = new Set<string>(["add", "remove", "lookup", "merge"]);

function validateUintArray(arr: unknown, ctx: string): asserts arr is number[] {
  if (!Array.isArray(arr)) {
    throw new RangeError(`${ctx} must be an array`);
  }
  for (let i = 0; i < arr.length; i += 1) {
    assertSafeUint(`${ctx}[${i}]`, arr[i]);
  }
}

function validateState(
  state: unknown,
  ctx: string,
): asserts state is TwoPhaseState {
  assertExactKeys(ctx, state, STATE_KEYS);
  validateUintArray(state.addSet, `${ctx}.addSet`);
  validateUintArray(state.removeSet, `${ctx}.removeSet`);
}

function validateOp(op: unknown, ctx: string): asserts op is SetOp {
  assertExactKeys(ctx, op, OP_KEYS);
  if (typeof op.op !== "string" || !VALID_OPS.has(op.op)) {
    throw new RangeError(`${ctx}.op must be add, remove, lookup, or merge`);
  }
  assertSafeUint(`${ctx}.element`, op.element);
  validateState(op.peer, `${ctx}.peer`);
}

export function normalizeSet(values: readonly number[]): number[] {
  return Array.from(new Set(values)).sort((a, b) => a - b);
}

export function normalizeState(state: TwoPhaseState): TwoPhaseState {
  return {
    addSet: normalizeSet(state.addSet),
    removeSet: normalizeSet(state.removeSet),
  };
}

export function unionSet(
  a: readonly number[],
  b: readonly number[],
): number[] {
  const merged = new Set<number>();
  for (const x of a) {
    merged.add(x);
  }
  for (const x of b) {
    merged.add(x);
  }
  return Array.from(merged).sort((x, y) => x - y);
}

export function mergeState(
  a: TwoPhaseState,
  b: TwoPhaseState,
): TwoPhaseState {
  return {
    addSet: unionSet(a.addSet, b.addSet),
    removeSet: unionSet(a.removeSet, b.removeSet),
  };
}

export function lookup(state: TwoPhaseState, element: number): boolean {
  return state.addSet.includes(element) && !state.removeSet.includes(element);
}

export function visibleElements(state: TwoPhaseState): number[] {
  const removed = new Set(state.removeSet);
  return normalizeSet(state.addSet).filter((elem) => !removed.has(elem));
}

function cloneState(state: TwoPhaseState): TwoPhaseState {
  return {
    addSet: [...state.addSet],
    removeSet: [...state.removeSet],
  };
}

function makeStep(
  op: SetOpKind,
  element: number,
  state: TwoPhaseState,
): SetStep {
  return {
    op,
    element,
    present: lookup(state, element),
    activeCount: visibleElements(state).length,
    state: cloneState(state),
  };
}

export function step(
  state: TwoPhaseState,
  op: SetOp,
): [TwoPhaseState, SetStep] {
  if (op.op === "add") {
    const nextState: TwoPhaseState = {
      addSet: unionSet(state.addSet, [op.element]),
      removeSet: [...state.removeSet],
    };
    return [nextState, makeStep(op.op, op.element, nextState)];
  }
  if (op.op === "remove") {
    const nextState: TwoPhaseState = {
      addSet: [...state.addSet],
      removeSet: unionSet(state.removeSet, [op.element]),
    };
    return [nextState, makeStep(op.op, op.element, nextState)];
  }
  if (op.op === "lookup") {
    const nextState = cloneState(state);
    return [nextState, makeStep(op.op, op.element, nextState)];
  }
  const nextState = mergeState(state, op.peer);
  return [nextState, makeStep(op.op, op.element, nextState)];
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

  let state = normalizeState(input.initial);
  const steps: SetStep[] = [];
  let addCount = 0;
  let removeCount = 0;
  let lookupTrueCount = 0;
  let lookupFalseCount = 0;
  let mergeCount = 0;

  for (const op of input.operations) {
    const [nextState, record] = step(state, op);
    state = nextState;
    if (record.op === "add") {
      addCount += 1;
    } else if (record.op === "remove") {
      removeCount += 1;
    } else if (record.op === "lookup") {
      if (record.present) {
        lookupTrueCount += 1;
      } else {
        lookupFalseCount += 1;
      }
    } else {
      mergeCount += 1;
    }
    steps.push(record);
  }

  const elements = visibleElements(state);
  return {
    finalState: state,
    elements,
    size: elements.length,
    steps,
    addCount,
    removeCount,
    lookupTrueCount,
    lookupFalseCount,
    mergeCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
