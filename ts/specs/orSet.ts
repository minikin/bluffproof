import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "or-set";

export type OrSetOpKind = "add" | "remove" | "merge";
export type StepOutcome = "applied" | "rejected";

export interface TagPair {
  elem: number;
  tag: number;
}

export interface OrSetOp {
  kind: OrSetOpKind;
  elem: number;
  peerLive: TagPair[];
  peerTombstones: TagPair[];
}

export interface OrSetState {
  live: TagPair[];
  tombstones: TagPair[];
}

export interface OrSetStep {
  kind: OrSetOpKind;
  outcome: StepOutcome;
  elem: number;
  assignedTag: number;
  removedCount: number;
  elements: number[];
  liveCount: number;
  tombstoneCount: number;
}

export interface SpecInput {
  initial: OrSetState;
  operations: OrSetOp[];
}

export interface SpecOutput {
  finalState: OrSetState;
  finalElements: number[];
  steps: OrSetStep[];
  appliedCount: number;
  rejectedCount: number;
}

const TOP_KEYS = ["initial", "operations"] as const;
const STATE_KEYS = ["live", "tombstones"] as const;
const PAIR_KEYS = ["elem", "tag"] as const;
const OP_KEYS = ["kind", "elem", "peerLive", "peerTombstones"] as const;
const VALID_KINDS = new Set<string>(["add", "remove", "merge"]);

function validatePairArray(arr: unknown, ctx: string): asserts arr is TagPair[] {
  if (!Array.isArray(arr)) {
    throw new RangeError(`${ctx} must be an array`);
  }
  for (let i = 0; i < arr.length; i += 1) {
    const itemCtx = `${ctx}[${i}]`;
    const pair: unknown = arr[i];
    assertExactKeys(itemCtx, pair, PAIR_KEYS);
    assertSafeUint(`${itemCtx}.elem`, pair.elem);
    assertSafeUint(`${itemCtx}.tag`, pair.tag);
  }
}

function validateState(state: unknown, ctx: string): asserts state is OrSetState {
  assertExactKeys(ctx, state, STATE_KEYS);
  validatePairArray(state.live, `${ctx}.live`);
  validatePairArray(state.tombstones, `${ctx}.tombstones`);
}

function validateOp(op: unknown, ctx: string): asserts op is OrSetOp {
  assertExactKeys(ctx, op, OP_KEYS);
  if (typeof op.kind !== "string" || !VALID_KINDS.has(op.kind)) {
    throw new RangeError(`${ctx}.kind must be add, remove, or merge`);
  }
  assertSafeUint(`${ctx}.elem`, op.elem);
  validatePairArray(op.peerLive, `${ctx}.peerLive`);
  validatePairArray(op.peerTombstones, `${ctx}.peerTombstones`);
}

function comparePairs(a: TagPair, b: TagPair): number {
  if (a.elem !== b.elem) {
    return a.elem < b.elem ? -1 : 1;
  }
  if (a.tag !== b.tag) {
    return a.tag < b.tag ? -1 : 1;
  }
  return 0;
}

function pairKey(pair: TagPair): string {
  return `${pair.elem}:${pair.tag}`;
}

export function normalizePairs(pairs: readonly TagPair[]): TagPair[] {
  const sorted = pairs.map((p) => ({ elem: p.elem, tag: p.tag })).sort(comparePairs);
  const out: TagPair[] = [];
  for (const pair of sorted) {
    const prev = out.length > 0 ? out[out.length - 1] : undefined;
    if (prev === undefined || prev.elem !== pair.elem || prev.tag !== pair.tag) {
      out.push(pair);
    }
  }
  return out;
}

export function unionPairs(a: readonly TagPair[], b: readonly TagPair[]): TagPair[] {
  return normalizePairs([...a, ...b]);
}

export function diffPairs(
  live: readonly TagPair[],
  tombstones: readonly TagPair[],
): TagPair[] {
  const tomSet = new Set(tombstones.map(pairKey));
  return live
    .filter((p) => !tomSet.has(pairKey(p)))
    .map((p) => ({ elem: p.elem, tag: p.tag }));
}

export function elementsOf(live: readonly TagPair[]): number[] {
  const sorted = live.map((p) => p.elem).sort((a, b) => a - b);
  const out: number[] = [];
  for (const elem of sorted) {
    if (out.length === 0 || out[out.length - 1] !== elem) {
      out.push(elem);
    }
  }
  return out;
}

export function maxTag(state: OrSetState): number {
  let max = 0;
  for (const pair of state.live) {
    if (pair.tag > max) {
      max = pair.tag;
    }
  }
  for (const pair of state.tombstones) {
    if (pair.tag > max) {
      max = pair.tag;
    }
  }
  return max;
}

export function mergeStates(a: OrSetState, b: OrSetState): OrSetState {
  const tombstones = unionPairs(a.tombstones, b.tombstones);
  const live = diffPairs(unionPairs(a.live, b.live), tombstones);
  return { live, tombstones };
}

export function initState(initial: OrSetState): OrSetState {
  return mergeStates(initial, { live: [], tombstones: [] });
}

export function step(state: OrSetState, op: OrSetOp): [OrSetState, OrSetStep] {
  if (op.kind === "add") {
    const m = maxTag(state);
    if (m < MAX_SAFE_INT) {
      const freshTag = m + 1;
      const nextLive = unionPairs(state.live, [{ elem: op.elem, tag: freshTag }]);
      const nextState: OrSetState = {
        live: nextLive,
        tombstones: state.tombstones.map((p) => ({ elem: p.elem, tag: p.tag })),
      };
      return [
        nextState,
        {
          kind: "add",
          outcome: "applied",
          elem: op.elem,
          assignedTag: freshTag,
          removedCount: 0,
          elements: elementsOf(nextLive),
          liveCount: nextLive.length,
          tombstoneCount: nextState.tombstones.length,
        },
      ];
    }
    return [
      state,
      {
        kind: "add",
        outcome: "rejected",
        elem: op.elem,
        assignedTag: 0,
        removedCount: 0,
        elements: elementsOf(state.live),
        liveCount: state.live.length,
        tombstoneCount: state.tombstones.length,
      },
    ];
  }

  if (op.kind === "remove") {
    const observed = state.live.filter((p) => p.elem === op.elem);
    if (observed.length === 0) {
      return [
        state,
        {
          kind: "remove",
          outcome: "rejected",
          elem: op.elem,
          assignedTag: 0,
          removedCount: 0,
          elements: elementsOf(state.live),
          liveCount: state.live.length,
          tombstoneCount: state.tombstones.length,
        },
      ];
    }
    const nextLive = state.live
      .filter((p) => p.elem !== op.elem)
      .map((p) => ({ elem: p.elem, tag: p.tag }));
    const nextTombstones = unionPairs(state.tombstones, observed);
    const nextState: OrSetState = {
      live: nextLive,
      tombstones: nextTombstones,
    };
    return [
      nextState,
      {
        kind: "remove",
        outcome: "applied",
        elem: op.elem,
        assignedTag: 0,
        removedCount: observed.length,
        elements: elementsOf(nextLive),
        liveCount: nextLive.length,
        tombstoneCount: nextTombstones.length,
      },
    ];
  }

  const nextState = mergeStates(state, {
    live: op.peerLive,
    tombstones: op.peerTombstones,
  });
  return [
    nextState,
    {
      kind: "merge",
      outcome: "applied",
      elem: op.elem,
      assignedTag: 0,
      removedCount: 0,
      elements: elementsOf(nextState.live),
      liveCount: nextState.live.length,
      tombstoneCount: nextState.tombstones.length,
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

  let state = initState(input.initial);
  const steps: OrSetStep[] = [];
  let appliedCount = 0;
  let rejectedCount = 0;

  for (const op of input.operations) {
    const [nextState, rec] = step(state, op);
    state = nextState;
    if (rec.outcome === "applied") {
      appliedCount += 1;
    } else {
      rejectedCount += 1;
    }
    steps.push(rec);
  }

  return {
    finalState: state,
    finalElements: elementsOf(state.live),
    steps,
    appliedCount,
    rejectedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
