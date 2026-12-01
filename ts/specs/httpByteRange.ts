import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "http-byte-range";

export type RangeKind = "bounds" | "suffix" | "open";
export type RangeStatus = "satisfiable" | "unsatisfiable";
export type UnsatisfiableReason =
  | "none"
  | "emptyEntity"
  | "invertedBounds"
  | "startOutOfRange"
  | "zeroSuffix";

export interface SpecInput {
  entityLen: number;
  kind: RangeKind;
  start: number;
  end: number;
}

export interface SpecOutput {
  status: RangeStatus;
  satisfiable: boolean;
  reason: UnsatisfiableReason;
  resolvedStart: number;
  resolvedEnd: number;
  byteLength: number;
}

const VALID_KINDS = new Set<string>(["bounds", "suffix", "open"]);
const INPUT_KEYS = ["entityLen", "kind", "start", "end"] as const;

function validateInput(input: unknown): asserts input is SpecInput {
  assertExactKeys("payload", input, INPUT_KEYS);
  assertSafeUint("payload.entityLen", input.entityLen);
  if (typeof input.kind !== "string" || !VALID_KINDS.has(input.kind)) {
    throw new RangeError(
      `payload.kind must be 'bounds', 'suffix', or 'open', got ${String(input.kind)}`,
    );
  }
  assertSafeUint("payload.start", input.start);
  assertSafeUint("payload.end", input.end);
}

function mkUnsatisfiable(reason: UnsatisfiableReason): SpecOutput {
  return {
    status: "unsatisfiable",
    satisfiable: false,
    reason,
    resolvedStart: 0,
    resolvedEnd: 0,
    byteLength: 0,
  };
}

function mkSatisfiable(resolvedStart: number, resolvedEnd: number): SpecOutput {
  return {
    status: "satisfiable",
    satisfiable: true,
    reason: "none",
    resolvedStart,
    resolvedEnd,
    byteLength: resolvedEnd - resolvedStart + 1,
  };
}

export function evaluate(input: SpecInput): SpecOutput {
  validateInput(input);
  const { entityLen, kind, start, end } = input;

  if (kind === "bounds") {
    if (end < start) {
      return mkUnsatisfiable("invertedBounds");
    }
    if (entityLen === 0) {
      return mkUnsatisfiable("emptyEntity");
    }
    if (start >= entityLen) {
      return mkUnsatisfiable("startOutOfRange");
    }
    return mkSatisfiable(start, Math.min(end, entityLen - 1));
  }

  if (kind === "suffix") {
    if (end === 0) {
      return mkUnsatisfiable("zeroSuffix");
    }
    if (entityLen === 0) {
      return mkUnsatisfiable("emptyEntity");
    }
    const resolvedStart = end >= entityLen ? 0 : entityLen - end;
    return mkSatisfiable(resolvedStart, entityLen - 1);
  }

  if (entityLen === 0) {
    return mkUnsatisfiable("emptyEntity");
  }
  if (start >= entityLen) {
    return mkUnsatisfiable("startOutOfRange");
  }
  return mkSatisfiable(start, entityLen - 1);
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
