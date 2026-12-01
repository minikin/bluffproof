import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "gcra";

export interface Config {
  emissionInterval: number;
  delayTolerance: number;
}

export interface Request {
  timestampMs: number;
  cost: number;
}

export type Outcome = "allowed" | "denied";

export interface WireState {
  tatCapped: number;
  tatOverflowed: boolean;
}

export interface Decision {
  timestampMs: number;
  cost: number;
  outcome: Outcome;
  tatCapped: number;
  tatOverflowed: boolean;
}

export interface SpecInput {
  config: Config;
  requests: Request[];
}

export interface SpecOutput {
  finalState: WireState;
  decisions: Decision[];
  allowedCount: number;
  deniedCount: number;
}

const TOP_KEYS = ["config", "requests"] as const;
const CONFIG_KEYS = ["emissionInterval", "delayTolerance"] as const;
const REQUEST_KEYS = ["timestampMs", "cost"] as const;
const MAX_SAFE_BIG = BigInt(MAX_SAFE_INT);

function validateConfig(config: unknown): asserts config is Config {
  assertExactKeys("config", config, CONFIG_KEYS);
  assertSafeUint("config.emissionInterval", config.emissionInterval);
  assertSafeUint("config.delayTolerance", config.delayTolerance);
}

function validateRequest(request: unknown, ctx = "request"): asserts request is Request {
  assertExactKeys(ctx, request, REQUEST_KEYS);
  assertSafeUint(`${ctx}.timestampMs`, request.timestampMs);
  assertSafeUint(`${ctx}.cost`, request.cost);
}

export function toWireState(tat: bigint): WireState {
  const tatOverflowed = tat > MAX_SAFE_BIG;
  const tatCapped = Number(tatOverflowed ? MAX_SAFE_BIG : tat);
  return { tatCapped, tatOverflowed };
}

export function step(
  config: Config,
  tat: bigint,
  request: Request,
): [bigint, Decision] {
  const ts = BigInt(request.timestampMs);
  const base = ts > tat ? ts : tat;
  if (ts + BigInt(config.delayTolerance) >= base) {
    // Use BigInt so base + cost * emissionInterval stays exact above Number.MAX_SAFE_INTEGER.
    const nextTat = base + BigInt(request.cost) * BigInt(config.emissionInterval);
    const wire = toWireState(nextTat);
    return [
      nextTat,
      {
        timestampMs: request.timestampMs,
        cost: request.cost,
        outcome: "allowed",
        tatCapped: wire.tatCapped,
        tatOverflowed: wire.tatOverflowed,
      },
    ];
  }
  const wire = toWireState(tat);
  return [
    tat,
    {
      timestampMs: request.timestampMs,
      cost: request.cost,
      outcome: "denied",
      tatCapped: wire.tatCapped,
      tatOverflowed: wire.tatOverflowed,
    },
  ];
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  validateConfig(input.config);
  if (!Array.isArray(input.requests)) {
    throw new RangeError("payload.requests must be an array");
  }
  for (let i = 0; i < input.requests.length; i += 1) {
    validateRequest(input.requests[i], `requests[${i}]`);
  }

  let tat = 0n;
  const decisions: Decision[] = [];
  let allowedCount = 0;
  let deniedCount = 0;

  for (const req of input.requests) {
    const [nextTat, decision] = step(input.config, tat, req);
    tat = nextTat;
    if (decision.outcome === "allowed") {
      allowedCount += 1;
    } else {
      deniedCount += 1;
    }
    decisions.push(decision);
  }

  return {
    finalState: toWireState(tat),
    decisions,
    allowedCount,
    deniedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
