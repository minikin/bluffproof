import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "mv-register";
export const MAX_REPLICAS = 32;

export type RegisterOpKind = "write" | "merge";
export type StepOutcome = "applied" | "rejected";

export interface Sibling {
  value: number;
  versionClock: number[];
}

export interface RegisterOp {
  kind: RegisterOpKind;
  replica: number;
  value: number;
  peer: Sibling[];
}

export interface RegisterStep {
  kind: RegisterOpKind;
  outcome: StepOutcome;
  siblings: Sibling[];
  values: number[];
  siblingCount: number;
}

export interface SpecInput {
  nodeCount: number;
  initial: Sibling[];
  operations: RegisterOp[];
}

export interface SpecOutput {
  effectiveNodeCount: number;
  finalSiblings: Sibling[];
  finalValues: number[];
  steps: RegisterStep[];
  appliedCount: number;
  rejectedCount: number;
}

const TOP_KEYS = ["nodeCount", "initial", "operations"] as const;
const SIBLING_KEYS = ["value", "versionClock"] as const;
const OP_KEYS = ["kind", "replica", "value", "peer"] as const;
const VALID_KINDS = new Set<string>(["write", "merge"]);

function validateSiblingArray(arr: unknown, ctx: string): asserts arr is Sibling[] {
  if (!Array.isArray(arr)) {
    throw new RangeError(`${ctx} must be an array`);
  }
  for (let i = 0; i < arr.length; i += 1) {
    const itemCtx = `${ctx}[${i}]`;
    const item: unknown = arr[i];
    assertExactKeys(itemCtx, item, SIBLING_KEYS);
    assertSafeUint(`${itemCtx}.value`, item.value);
    if (!Array.isArray(item.versionClock)) {
      throw new RangeError(`${itemCtx}.versionClock must be an array`);
    }
    for (let c = 0; c < item.versionClock.length; c += 1) {
      assertSafeUint(`${itemCtx}.versionClock[${c}]`, item.versionClock[c]);
    }
  }
}

function validateOp(op: unknown, ctx: string): asserts op is RegisterOp {
  assertExactKeys(ctx, op, OP_KEYS);
  if (typeof op.kind !== "string" || !VALID_KINDS.has(op.kind)) {
    throw new RangeError(`${ctx}.kind must be write or merge`);
  }
  assertSafeUint(`${ctx}.replica`, op.replica);
  assertSafeUint(`${ctx}.value`, op.value);
  validateSiblingArray(op.peer, `${ctx}.peer`);
}

export function normalizeClock(
  nodeCount: number,
  clock: readonly number[],
): number[] {
  const out: number[] = [];
  for (let i = 0; i < nodeCount; i += 1) {
    out.push(i < clock.length ? clock[i] : 0);
  }
  return out;
}

export function clockLe(a: readonly number[], b: readonly number[]): boolean {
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

export function clockLt(a: readonly number[], b: readonly number[]): boolean {
  return clockLe(a, b) && !clockLe(b, a);
}

function compareClocksLex(a: readonly number[], b: readonly number[]): number {
  const len = Math.min(a.length, b.length);
  for (let i = 0; i < len; i += 1) {
    if (a[i] !== b[i]) {
      return a[i] < b[i] ? -1 : 1;
    }
  }
  if (a.length !== b.length) {
    return a.length < b.length ? -1 : 1;
  }
  return 0;
}

function compareSiblings(a: Sibling, b: Sibling): number {
  if (a.value !== b.value) {
    return a.value < b.value ? -1 : 1;
  }
  return compareClocksLex(a.versionClock, b.versionClock);
}

function cloneSibling(s: Sibling): Sibling {
  return { value: s.value, versionClock: [...s.versionClock] };
}

export function pruneSiblings(
  nodeCount: number,
  siblings: readonly Sibling[],
): Sibling[] {
  const norm = siblings.map((s) => ({
    value: s.value,
    versionClock: normalizeClock(nodeCount, s.versionClock),
  }));
  const survivors = norm.filter(
    (a) => !norm.some((b) => clockLt(a.versionClock, b.versionClock)),
  );
  survivors.sort(compareSiblings);
  const out: Sibling[] = [];
  for (const sib of survivors) {
    const prev = out.length > 0 ? out[out.length - 1] : undefined;
    if (prev === undefined || compareSiblings(prev, sib) !== 0) {
      out.push(sib);
    }
  }
  return out;
}

export function mergeSiblings(
  nodeCount: number,
  a: readonly Sibling[],
  b: readonly Sibling[],
): Sibling[] {
  return pruneSiblings(nodeCount, [...a, ...b]);
}

export function valuesOf(siblings: readonly Sibling[]): number[] {
  const sorted = siblings.map((s) => s.value).sort((a, b) => a - b);
  const out: number[] = [];
  for (const val of sorted) {
    if (out.length === 0 || out[out.length - 1] !== val) {
      out.push(val);
    }
  }
  return out;
}

function mergeAllClocks(
  nodeCount: number,
  siblings: readonly Sibling[],
): number[] {
  const acc = normalizeClock(nodeCount, []);
  for (const sib of siblings) {
    const norm = normalizeClock(nodeCount, sib.versionClock);
    for (let i = 0; i < nodeCount; i += 1) {
      if (norm[i] > acc[i]) {
        acc[i] = norm[i];
      }
    }
  }
  return acc;
}

export function step(
  effNodes: number,
  siblings: readonly Sibling[],
  op: RegisterOp,
): [Sibling[], RegisterStep] {
  if (op.kind === "write") {
    if (op.replica < effNodes) {
      const baseClock = mergeAllClocks(effNodes, siblings);
      if (baseClock[op.replica] < MAX_SAFE_INT) {
        const nextClock = [...baseClock];
        nextClock[op.replica] += 1;
        const nextSiblings: Sibling[] = [
          { value: op.value, versionClock: nextClock },
        ];
        return [
          nextSiblings.map(cloneSibling),
          {
            kind: "write",
            outcome: "applied",
            siblings: nextSiblings.map(cloneSibling),
            values: [op.value],
            siblingCount: 1,
          },
        ];
      }
    }
    const unchanged = siblings.map(cloneSibling);
    return [
      unchanged,
      {
        kind: "write",
        outcome: "rejected",
        siblings: unchanged.map(cloneSibling),
        values: valuesOf(unchanged),
        siblingCount: unchanged.length,
      },
    ];
  }

  const nextSiblings = mergeSiblings(effNodes, siblings, op.peer);
  return [
    nextSiblings.map(cloneSibling),
    {
      kind: "merge",
      outcome: "applied",
      siblings: nextSiblings.map(cloneSibling),
      values: valuesOf(nextSiblings),
      siblingCount: nextSiblings.length,
    },
  ];
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  assertSafeUint("payload.nodeCount", input.nodeCount);
  validateSiblingArray(input.initial, "initial");
  if (!Array.isArray(input.operations)) {
    throw new RangeError("payload.operations must be an array");
  }
  for (let i = 0; i < input.operations.length; i += 1) {
    validateOp(input.operations[i], `operations[${i}]`);
  }

  const effNodes = Math.min(MAX_REPLICAS, input.nodeCount);
  let siblings = pruneSiblings(effNodes, input.initial);
  const steps: RegisterStep[] = [];
  let appliedCount = 0;
  let rejectedCount = 0;

  for (const op of input.operations) {
    const [nextSiblings, rec] = step(effNodes, siblings, op);
    siblings = nextSiblings;
    if (rec.outcome === "applied") {
      appliedCount += 1;
    } else {
      rejectedCount += 1;
    }
    steps.push(rec);
  }

  return {
    effectiveNodeCount: effNodes,
    finalSiblings: siblings,
    finalValues: valuesOf(siblings),
    steps,
    appliedCount,
    rejectedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
