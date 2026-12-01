import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "vector-clock";

export type OpKind = "tick" | "merge" | "compare";

export type CausalOrder = "before" | "after" | "equal" | "concurrent";

export interface Operation {
  kind: OpKind;
  nodeA: number;
  nodeB: number;
}

export interface SpecInput {
  initialClocks: number[][];
  operations: Operation[];
}

export interface StepResult {
  kind: OpKind;
  nodeA: number;
  nodeB: number;
  applied: boolean;
  order: CausalOrder | null;
  clock: number[];
}

export interface SpecOutput {
  nodeCount: number;
  finalClocks: number[][];
  steps: StepResult[];
  appliedCount: number;
  beforeCount: number;
  afterCount: number;
  equalCount: number;
  concurrentCount: number;
}

const TOP_KEYS = ["initialClocks", "operations"] as const;
const OP_KEYS = ["kind", "nodeA", "nodeB"] as const;

function assertOpKind(ctx: string, value: unknown): asserts value is OpKind {
  if (value !== "tick" && value !== "merge" && value !== "compare") {
    throw new RangeError(
      `${ctx}.kind must be 'tick', 'merge', or 'compare', got ${String(value)}`,
    );
  }
}

function validateInput(input: unknown): asserts input is SpecInput {
  assertExactKeys("payload", input, TOP_KEYS);
  if (!Array.isArray(input.initialClocks)) {
    throw new RangeError("payload.initialClocks must be an array");
  }
  assertSafeUint("nodeCount", input.initialClocks.length);
  for (let r = 0; r < input.initialClocks.length; r += 1) {
    const row: unknown = input.initialClocks[r];
    if (!Array.isArray(row)) {
      throw new RangeError(`initialClocks[${r}] must be an array`);
    }
    for (let c = 0; c < row.length; c += 1) {
      assertSafeUint(`initialClocks[${r}][${c}]`, row[c]);
    }
  }
  if (!Array.isArray(input.operations)) {
    throw new RangeError("payload.operations must be an array");
  }
  assertSafeUint("operations.length", input.operations.length);
  for (let i = 0; i < input.operations.length; i += 1) {
    const ctx = `operations[${i}]`;
    const op: unknown = input.operations[i];
    assertExactKeys(ctx, op, OP_KEYS);
    assertOpKind(ctx, op.kind);
    assertSafeUint(`${ctx}.nodeA`, op.nodeA);
    assertSafeUint(`${ctx}.nodeB`, op.nodeB);
  }
}

function normalizeClock(n: number, row: readonly number[]): number[] {
  const out: number[] = [];
  for (let i = 0; i < n; i += 1) {
    out.push(i < row.length ? row[i] : 0);
  }
  return out;
}

function safeSucc(v: number): number {
  return v < MAX_SAFE_INT ? v + 1 : v;
}

function mergeClocks(a: readonly number[], b: readonly number[]): number[] {
  const minLen = Math.min(a.length, b.length);
  const out: number[] = [];
  for (let i = 0; i < minLen; i += 1) {
    out.push(Math.max(a[i], b[i]));
  }
  for (let i = minLen; i < a.length; i += 1) {
    out.push(a[i]);
  }
  for (let i = minLen; i < b.length; i += 1) {
    out.push(b[i]);
  }
  return out;
}

function leClock(a: readonly number[], b: readonly number[]): boolean {
  if (a.length !== b.length) {
    return false;
  }
  for (let i = 0; i < a.length; i += 1) {
    if (a[i] > b[i]) {
      return false;
    }
  }
  return true;
}

function compareClocks(a: readonly number[], b: readonly number[]): CausalOrder {
  const aLeB = leClock(a, b);
  const bLeA = leClock(b, a);
  if (aLeB && bLeA) {
    return "equal";
  }
  if (aLeB) {
    return "before";
  }
  if (bLeA) {
    return "after";
  }
  return "concurrent";
}

function stepClock(clocks: number[][], op: Operation): StepResult {
  const n = clocks.length;
  if (op.kind === "tick") {
    if (op.nodeA < n) {
      const next = [...clocks[op.nodeA]];
      next[op.nodeA] = safeSucc(next[op.nodeA]);
      clocks[op.nodeA] = next;
      return {
        kind: op.kind,
        nodeA: op.nodeA,
        nodeB: op.nodeB,
        applied: true,
        order: null,
        clock: [...next],
      };
    }
  } else if (op.kind === "merge") {
    if (op.nodeA < n && op.nodeB < n) {
      const merged = mergeClocks(clocks[op.nodeA], clocks[op.nodeB]);
      clocks[op.nodeA] = merged;
      return {
        kind: op.kind,
        nodeA: op.nodeA,
        nodeB: op.nodeB,
        applied: true,
        order: null,
        clock: [...merged],
      };
    }
  } else if (op.nodeA < n && op.nodeB < n) {
    const order = compareClocks(clocks[op.nodeA], clocks[op.nodeB]);
    return {
      kind: op.kind,
      nodeA: op.nodeA,
      nodeB: op.nodeB,
      applied: true,
      order,
      clock: [...clocks[op.nodeA]],
    };
  }

  return {
    kind: op.kind,
    nodeA: op.nodeA,
    nodeB: op.nodeB,
    applied: false,
    order: null,
    clock: [],
  };
}

export function evaluate(input: SpecInput): SpecOutput {
  validateInput(input);
  const nodeCount = input.initialClocks.length;
  const clocks = input.initialClocks.map((row) => normalizeClock(nodeCount, row));
  const steps: StepResult[] = [];
  let appliedCount = 0;
  let beforeCount = 0;
  let afterCount = 0;
  let equalCount = 0;
  let concurrentCount = 0;

  for (const op of input.operations) {
    const res = stepClock(clocks, op);
    if (res.applied) {
      appliedCount += 1;
    }
    if (res.order === "before") {
      beforeCount += 1;
    } else if (res.order === "after") {
      afterCount += 1;
    } else if (res.order === "equal") {
      equalCount += 1;
    } else if (res.order === "concurrent") {
      concurrentCount += 1;
    }
    steps.push(res);
  }

  return {
    nodeCount,
    finalClocks: clocks,
    steps,
    appliedCount,
    beforeCount,
    afterCount,
    equalCount,
    concurrentCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
