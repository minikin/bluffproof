import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "sliding-window";
export const BASIS_POINTS = 10_000;

export interface Config {
  windowMs: number;
  maxWeight: number;
}

export interface Request {
  timestampMs: number;
  cost: number;
}

export type Outcome = "allowed" | "denied";

export interface WindowState {
  prevCount: number;
  curCount: number;
  windowStart: number;
}

export interface Decision {
  timestampMs: number;
  cost: number;
  outcome: Outcome;
  prevCount: number;
  curCount: number;
  windowStart: number;
  weightedBpsCapped: number;
  weightedExceededSafe: boolean;
}

export interface SpecInput {
  config: Config;
  requests: Request[];
}

export interface SpecOutput {
  finalState: WindowState;
  decisions: Decision[];
  allowedCount: number;
  deniedCount: number;
}

const TOP_KEYS = ["config", "requests"] as const;
const CONFIG_KEYS = ["windowMs", "maxWeight"] as const;
const REQUEST_KEYS = ["timestampMs", "cost"] as const;
const MAX_SAFE_BIG = BigInt(MAX_SAFE_INT);
const BPS_BIG = BigInt(BASIS_POINTS);

function validateConfig(config: unknown): asserts config is Config {
  assertExactKeys("config", config, CONFIG_KEYS);
  assertSafeUint("config.windowMs", config.windowMs);
  assertSafeUint("config.maxWeight", config.maxWeight);
}

function validateRequest(request: unknown, ctx = "request"): asserts request is Request {
  assertExactKeys(ctx, request, REQUEST_KEYS);
  assertSafeUint(`${ctx}.timestampMs`, request.timestampMs);
  assertSafeUint(`${ctx}.cost`, request.cost);
}

export function initState(): WindowState {
  return { prevCount: 0, curCount: 0, windowStart: 0 };
}

export function rotateWindow(
  config: Config,
  state: WindowState,
  nowMs: number,
): [WindowState, number] {
  if (config.windowMs === 0) {
    if (nowMs <= state.windowStart) {
      return [state, 0];
    }
    return [{ prevCount: 0, curCount: 0, windowStart: nowMs }, 0];
  }
  if (nowMs < state.windowStart) {
    return [state, 0];
  }
  const delta = BigInt(nowMs - state.windowStart);
  const windowBig = BigInt(config.windowMs);
  const steps = delta / windowBig;
  const elapsed = Number(delta % windowBig);
  if (steps === 0n) {
    return [state, elapsed];
  }
  if (steps === 1n) {
    return [
      {
        prevCount: state.curCount,
        curCount: 0,
        windowStart: state.windowStart + config.windowMs,
      },
      elapsed,
    ];
  }
  return [
    {
      prevCount: 0,
      curCount: 0,
      windowStart: state.windowStart + Number(steps * windowBig),
    },
    elapsed,
  ];
}

export function weightedBps(
  config: Config,
  state: WindowState,
  elapsed: number,
): bigint {
  const curTerm = BigInt(state.curCount) * BPS_BIG;
  if (config.windowMs === 0) {
    return curTerm;
  }
  // Use BigInt so prevCount * (windowMs - elapsed) * 10000 never overflows IEEE-754 integers.
  const remaining = BigInt(config.windowMs - elapsed);
  const prevTerm = (BigInt(state.prevCount) * remaining * BPS_BIG) / BigInt(config.windowMs);
  return prevTerm + curTerm;
}

export function step(
  config: Config,
  state: WindowState,
  request: Request,
): [WindowState, Decision] {
  const [rot, elapsed] = rotateWindow(config, state, request.timestampMs);
  const weighted = weightedBps(config, rot, elapsed);
  const weightedExceededSafe = weighted > MAX_SAFE_BIG;
  const weightedBpsCapped = Number(weightedExceededSafe ? MAX_SAFE_BIG : weighted);

  const candidate = weighted + BigInt(request.cost) * BPS_BIG;
  const limit = BigInt(config.maxWeight) * BPS_BIG;
  if (candidate <= limit) {
    const nextState: WindowState = {
      prevCount: rot.prevCount,
      curCount: rot.curCount + request.cost,
      windowStart: rot.windowStart,
    };
    return [
      nextState,
      {
        timestampMs: request.timestampMs,
        cost: request.cost,
        outcome: "allowed",
        prevCount: nextState.prevCount,
        curCount: nextState.curCount,
        windowStart: nextState.windowStart,
        weightedBpsCapped,
        weightedExceededSafe,
      },
    ];
  }

  return [
    rot,
    {
      timestampMs: request.timestampMs,
      cost: request.cost,
      outcome: "denied",
      prevCount: rot.prevCount,
      curCount: rot.curCount,
      windowStart: rot.windowStart,
      weightedBpsCapped,
      weightedExceededSafe,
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

  let state = initState();
  const decisions: Decision[] = [];
  let allowedCount = 0;
  let deniedCount = 0;

  for (const req of input.requests) {
    const [nextState, decision] = step(input.config, state, req);
    state = nextState;
    if (decision.outcome === "allowed") {
      allowedCount += 1;
    } else {
      deniedCount += 1;
    }
    decisions.push(decision);
  }

  return {
    finalState: state,
    decisions,
    allowedCount,
    deniedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
