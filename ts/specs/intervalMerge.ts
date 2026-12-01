import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "interval-merge";

export interface Interval {
  start: number;
  stop: number;
}

export interface SpecInput {
  intervals: Interval[];
}

export interface SpecOutput {
  merged: Interval[];
  inputCount: number;
  keptCount: number;
  droppedCount: number;
  mergedCount: number;
  totalCovered: number;
}

const TOP_KEYS = ["intervals"] as const;
const INTERVAL_KEYS = ["start", "stop"] as const;

function validateInterval(raw: unknown, ctx: string): asserts raw is Interval {
  assertExactKeys(ctx, raw, INTERVAL_KEYS);
  assertSafeUint(`${ctx}.start`, raw.start);
  assertSafeUint(`${ctx}.stop`, raw.stop);
}

export function normalizeIntervals(
  intervals: readonly Interval[],
): { merged: Interval[]; keptCount: number } {
  const valid = intervals
    .filter((iv) => iv.start < iv.stop)
    .map((iv) => ({ start: iv.start, stop: iv.stop }));
  const keptCount = valid.length;

  valid.sort((a, b) => {
    if (a.start < b.start) return -1;
    if (a.start > b.start) return 1;
    if (a.stop < b.stop) return -1;
    if (a.stop > b.stop) return 1;
    return 0;
  });

  const merged: Interval[] = [];
  for (const iv of valid) {
    if (merged.length > 0 && iv.start <= merged[merged.length - 1].stop) {
      const last = merged[merged.length - 1];
      if (iv.stop > last.stop) {
        last.stop = iv.stop;
      }
    } else {
      merged.push({ start: iv.start, stop: iv.stop });
    }
  }
  return { merged, keptCount };
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  if (!Array.isArray(input.intervals)) {
    throw new RangeError("intervals must be an array");
  }
  for (let i = 0; i < input.intervals.length; i += 1) {
    validateInterval(input.intervals[i], `intervals[${i}]`);
  }

  const inputCount = input.intervals.length;
  const { merged, keptCount } = normalizeIntervals(input.intervals);
  let totalCovered = 0n;
  for (const iv of merged) {
    totalCovered += BigInt(iv.stop - iv.start);
  }

  return {
    merged,
    inputCount,
    keptCount,
    droppedCount: inputCount - keptCount,
    mergedCount: merged.length,
    totalCovered: Number(totalCovered),
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
