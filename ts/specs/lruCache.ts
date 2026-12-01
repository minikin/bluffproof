import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "lru-cache";

export type CacheOpKind = "get" | "put";
export type StepOutcome =
  | "hit"
  | "miss"
  | "inserted"
  | "updated"
  | "evicted"
  | "ignored";

export interface CacheOp {
  kind: CacheOpKind;
  key: number;
  value: number;
}

export interface CacheEntry {
  key: number;
  value: number;
}

export interface CacheStep {
  kind: CacheOpKind;
  key: number;
  outcome: StepOutcome;
  foundValue: number | null;
  evictedKey: number | null;
  orderKeys: number[];
}

export interface SpecInput {
  capacity: number;
  ops: CacheOp[];
}

export interface SpecOutput {
  capacity: number;
  entries: CacheEntry[];
  orderKeys: number[];
  steps: CacheStep[];
  hitCount: number;
  missCount: number;
  evictionCount: number;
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

function keysOf(entries: readonly CacheEntry[]): number[] {
  return entries.map((e) => e.key);
}

export function step(
  capacity: number,
  entries: readonly CacheEntry[],
  op: CacheOp,
): [CacheEntry[], CacheStep] {
  const next = entries.map((e) => ({ key: e.key, value: e.value }));

  if (op.kind === "get") {
    const idx = next.findIndex((e) => e.key === op.key);
    if (idx !== -1) {
      const [found] = next.splice(idx, 1);
      next.unshift(found);
      return [
        next,
        {
          kind: "get",
          key: op.key,
          outcome: "hit",
          foundValue: found.value,
          evictedKey: null,
          orderKeys: keysOf(next),
        },
      ];
    }
    return [
      next,
      {
        kind: "get",
        key: op.key,
        outcome: "miss",
        foundValue: null,
        evictedKey: null,
        orderKeys: keysOf(next),
      },
    ];
  }

  if (capacity === 0) {
    return [
      next,
      {
        kind: "put",
        key: op.key,
        outcome: "ignored",
        foundValue: null,
        evictedKey: null,
        orderKeys: keysOf(next),
      },
    ];
  }

  const idx = next.findIndex((e) => e.key === op.key);
  if (idx !== -1) {
    next.splice(idx, 1);
    next.unshift({ key: op.key, value: op.value });
    return [
      next,
      {
        kind: "put",
        key: op.key,
        outcome: "updated",
        foundValue: null,
        evictedKey: null,
        orderKeys: keysOf(next),
      },
    ];
  }

  if (next.length < capacity) {
    next.unshift({ key: op.key, value: op.value });
    return [
      next,
      {
        kind: "put",
        key: op.key,
        outcome: "inserted",
        foundValue: null,
        evictedKey: null,
        orderKeys: keysOf(next),
      },
    ];
  }

  const evicted = next.pop();
  next.unshift({ key: op.key, value: op.value });
  return [
    next,
    {
      kind: "put",
      key: op.key,
      outcome: "evicted",
      foundValue: null,
      evictedKey: evicted !== undefined ? evicted.key : null,
      orderKeys: keysOf(next),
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

  let entries: CacheEntry[] = [];
  const steps: CacheStep[] = [];
  let hitCount = 0;
  let missCount = 0;
  let evictionCount = 0;

  for (const op of input.ops) {
    const [nextEntries, rec] = step(input.capacity, entries, op);
    entries = nextEntries;
    if (rec.outcome === "hit") {
      hitCount += 1;
    } else if (rec.outcome === "miss") {
      missCount += 1;
    } else if (rec.outcome === "evicted") {
      evictionCount += 1;
    }
    steps.push(rec);
  }

  return {
    capacity: input.capacity,
    entries,
    orderKeys: keysOf(entries),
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
