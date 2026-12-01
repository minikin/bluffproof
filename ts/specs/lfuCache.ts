import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "lfu-cache";

export type OpKind = "get" | "put";
export type OpOutcome =
  | "hit"
  | "missed"
  | "updated"
  | "inserted"
  | "evictedAndInserted"
  | "ignored";

export interface CacheOp {
  kind: OpKind;
  key: number;
  value: number;
}

export interface CacheEntry {
  key: number;
  value: number;
  freq: number;
  seq: number;
}

export interface StepResult {
  kind: OpKind;
  key: number;
  outcome: OpOutcome;
  foundValue: number | null;
  evictedKey: number | null;
  cacheLen: number;
}

export interface SpecInput {
  capacity: number;
  ops: CacheOp[];
}

export interface SpecOutput {
  finalEntries: CacheEntry[];
  finalLen: number;
  steps: StepResult[];
  hitCount: number;
  missCount: number;
  evictionCount: number;
}

interface CacheState {
  entries: CacheEntry[];
  seq: number;
}

const TOP_KEYS = ["capacity", "ops"] as const;
const OP_KEYS = ["kind", "key", "value"] as const;
const VALID_KINDS = new Set<string>(["get", "put"]);

function validateOp(op: unknown, ctx: string): asserts op is CacheOp {
  assertExactKeys(ctx, op, OP_KEYS);
  if (typeof op.kind !== "string" || !VALID_KINDS.has(op.kind)) {
    throw new RangeError(`${ctx}.kind must be get or put`);
  }
  assertSafeUint(`${ctx}.key`, op.key);
  assertSafeUint(`${ctx}.value`, op.value);
}

function evictBetter(cand: CacheEntry, cur: CacheEntry): boolean {
  return (
    cand.freq < cur.freq || (cand.freq === cur.freq && cand.seq < cur.seq)
  );
}

function findVictimKey(entries: readonly CacheEntry[]): number | null {
  if (entries.length === 0) {
    return null;
  }
  let best = entries[0];
  for (let i = 1; i < entries.length; i += 1) {
    if (evictBetter(entries[i], best)) {
      best = entries[i];
    }
  }
  return best.key;
}

function stepGet(state: CacheState, key: number): [CacheState, StepResult] {
  const idx = state.entries.findIndex((e) => e.key === key);
  if (idx >= 0) {
    const nextSeq = state.seq + 1;
    const hit = state.entries[idx];
    const nextEntries = state.entries.map((entry, i) =>
      i === idx
        ? { ...entry, freq: entry.freq + 1, seq: nextSeq }
        : entry,
    );
    return [
      { entries: nextEntries, seq: nextSeq },
      {
        kind: "get",
        key,
        outcome: "hit",
        foundValue: hit.value,
        evictedKey: null,
        cacheLen: nextEntries.length,
      },
    ];
  }
  return [
    state,
    {
      kind: "get",
      key,
      outcome: "missed",
      foundValue: null,
      evictedKey: null,
      cacheLen: state.entries.length,
    },
  ];
}

function stepPut(
  capacity: number,
  state: CacheState,
  key: number,
  value: number,
): [CacheState, StepResult] {
  if (capacity === 0) {
    return [
      state,
      {
        kind: "put",
        key,
        outcome: "ignored",
        foundValue: null,
        evictedKey: null,
        cacheLen: state.entries.length,
      },
    ];
  }

  const nextSeq = state.seq + 1;
  const idx = state.entries.findIndex((e) => e.key === key);
  if (idx >= 0) {
    const nextEntries = state.entries.map((entry, i) =>
      i === idx
        ? { ...entry, value, freq: entry.freq + 1, seq: nextSeq }
        : entry,
    );
    return [
      { entries: nextEntries, seq: nextSeq },
      {
        kind: "put",
        key,
        outcome: "updated",
        foundValue: null,
        evictedKey: null,
        cacheLen: nextEntries.length,
      },
    ];
  }

  const newEntry: CacheEntry = { key, value, freq: 1, seq: nextSeq };
  if (state.entries.length < capacity) {
    const nextEntries = [...state.entries, newEntry];
    return [
      { entries: nextEntries, seq: nextSeq },
      {
        kind: "put",
        key,
        outcome: "inserted",
        foundValue: null,
        evictedKey: null,
        cacheLen: nextEntries.length,
      },
    ];
  }

  const victimKey = findVictimKey(state.entries);
  if (victimKey !== null) {
    const nextEntries = [
      ...state.entries.filter((e) => e.key !== victimKey),
      newEntry,
    ];
    return [
      { entries: nextEntries, seq: nextSeq },
      {
        kind: "put",
        key,
        outcome: "evictedAndInserted",
        foundValue: null,
        evictedKey: victimKey,
        cacheLen: nextEntries.length,
      },
    ];
  }

  return [
    state,
    {
      kind: "put",
      key,
      outcome: "ignored",
      foundValue: null,
      evictedKey: null,
      cacheLen: 0,
    },
  ];
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  assertSafeUint("payload.capacity", input.capacity);
  if (!Array.isArray(input.ops)) {
    throw new RangeError("payload.ops must be an array");
  }
  for (let i = 0; i < input.ops.length; i += 1) {
    validateOp(input.ops[i], `ops[${i}]`);
  }

  let state: CacheState = { entries: [], seq: 0 };
  const steps: StepResult[] = [];
  let hitCount = 0;
  let missCount = 0;
  let evictionCount = 0;

  for (const op of input.ops) {
    const [nextState, record] =
      op.kind === "get"
        ? stepGet(state, op.key)
        : stepPut(input.capacity, state, op.key, op.value);
    state = nextState;
    if (record.outcome === "hit") {
      hitCount += 1;
    } else if (record.outcome === "missed") {
      missCount += 1;
    } else if (record.outcome === "evictedAndInserted") {
      evictionCount += 1;
    }
    steps.push(record);
  }

  return {
    finalEntries: state.entries,
    finalLen: state.entries.length,
    steps,
    hitCount,
    missCount,
    evictionCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
