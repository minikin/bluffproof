import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "lamport-clock";

export type EventKind = "local" | "send" | "recv";
export type EventStatus = "applied" | "invalidNode" | "overflow";

export interface ClockEvent {
  nodeIdx: number;
  kind: EventKind;
  remoteClock: number;
}

export interface EventTrace {
  nodeIdx: number;
  kind: EventKind;
  remoteClock: number;
  status: EventStatus;
  prevClock: number;
  nextClock: number;
}

export interface SpecInput {
  initialClocks: number[];
  events: ClockEvent[];
}

export interface SpecOutput {
  finalClocks: number[];
  traces: EventTrace[];
  appliedCount: number;
  invalidNodeCount: number;
  overflowCount: number;
  maxClock: number;
}

const VALID_KINDS = new Set<string>(["local", "send", "recv"]);
const TOP_KEYS = ["initialClocks", "events"] as const;
const EVENT_KEYS = ["nodeIdx", "kind", "remoteClock"] as const;

function validateInput(input: unknown): asserts input is SpecInput {
  assertExactKeys("payload", input, TOP_KEYS);
  if (!Array.isArray(input.initialClocks)) {
    throw new RangeError("payload.initialClocks must be an array");
  }
  for (let i = 0; i < input.initialClocks.length; i += 1) {
    assertSafeUint(`initialClocks[${i}]`, input.initialClocks[i]);
  }
  if (!Array.isArray(input.events)) {
    throw new RangeError("payload.events must be an array");
  }
  for (let i = 0; i < input.events.length; i += 1) {
    const ctx = `events[${i}]`;
    const ev = input.events[i];
    assertExactKeys(ctx, ev, EVENT_KEYS);
    assertSafeUint(`${ctx}.nodeIdx`, ev.nodeIdx);
    if (typeof ev.kind !== "string" || !VALID_KINDS.has(ev.kind)) {
      throw new RangeError(`${ctx}.kind must be a valid EventKind`);
    }
    assertSafeUint(`${ctx}.remoteClock`, ev.remoteClock);
  }
}

export function evaluate(input: unknown): SpecOutput {
  validateInput(input);
  const clocks = [...input.initialClocks];
  const traces: EventTrace[] = [];
  let appliedCount = 0;
  let invalidNodeCount = 0;
  let overflowCount = 0;

  for (const ev of input.events) {
    if (ev.nodeIdx >= clocks.length) {
      invalidNodeCount += 1;
      traces.push({
        nodeIdx: ev.nodeIdx,
        kind: ev.kind,
        remoteClock: ev.remoteClock,
        status: "invalidNode",
        prevClock: 0,
        nextClock: 0,
      });
      continue;
    }

    const prev = clocks[ev.nodeIdx];
    const base = ev.kind === "recv" ? Math.max(prev, ev.remoteClock) : prev;
    if (base < MAX_SAFE_INT) {
      const next = base + 1;
      clocks[ev.nodeIdx] = next;
      appliedCount += 1;
      traces.push({
        nodeIdx: ev.nodeIdx,
        kind: ev.kind,
        remoteClock: ev.remoteClock,
        status: "applied",
        prevClock: prev,
        nextClock: next,
      });
    } else {
      overflowCount += 1;
      traces.push({
        nodeIdx: ev.nodeIdx,
        kind: ev.kind,
        remoteClock: ev.remoteClock,
        status: "overflow",
        prevClock: prev,
        nextClock: prev,
      });
    }
  }

  let maxClock = 0;
  for (const c of clocks) {
    if (c > maxClock) {
      maxClock = c;
    }
  }

  return {
    finalClocks: clocks,
    traces,
    appliedCount,
    invalidNodeCount,
    overflowCount,
    maxClock,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed);
}
