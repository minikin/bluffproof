import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "./wire.js";

export { MAX_SAFE_INT };

export interface Config {
  capacity: number;
  initialTokens: number;
  refillPerMs: number;
  initialTimeMs: number;
}

export interface Request {
  requestId: number;
  timestampMs: number;
  cost: number;
}

export type Outcome = "allowed" | "denied" | "duplicate";

export interface Decision {
  requestId: number;
  outcome: Outcome;
  remainingTokens: number;
  effectiveTimeMs: number;
}

export interface BucketState {
  tokens: number;
  lastRefillMs: number;
  seenIds: number[];
}

export interface OracleRequest {
  config: Config;
  requests: Request[];
}

export interface OracleResponse {
  finalState: BucketState;
  decisions: Decision[];
  allowedCount: number;
  deniedCount: number;
  duplicateCount: number;
}

const TOP_KEYS = ["config", "requests"] as const;
const CONFIG_KEYS = [
  "capacity",
  "initialTokens",
  "refillPerMs",
  "initialTimeMs",
] as const;
const STATE_KEYS = ["tokens", "lastRefillMs", "seenIds"] as const;
const REQUEST_KEYS = ["requestId", "timestampMs", "cost"] as const;

function validateConfig(config: unknown): asserts config is Config {
  assertExactKeys("config", config, CONFIG_KEYS);
  assertSafeUint("config.capacity", config.capacity);
  assertSafeUint("config.initialTokens", config.initialTokens);
  assertSafeUint("config.refillPerMs", config.refillPerMs);
  assertSafeUint("config.initialTimeMs", config.initialTimeMs);
}

function validateState(state: unknown): asserts state is BucketState {
  assertExactKeys("state", state, STATE_KEYS);
  assertSafeUint("state.tokens", state.tokens);
  assertSafeUint("state.lastRefillMs", state.lastRefillMs);
  if (!Array.isArray(state.seenIds)) {
    throw new RangeError("state.seenIds must be an array");
  }
  for (let i = 0; i < state.seenIds.length; i += 1) {
    assertSafeUint(`state.seenIds[${i}]`, state.seenIds[i]);
  }
}

function validateRequest(
  request: unknown,
  ctx = "request",
): asserts request is Request {
  assertExactKeys(ctx, request, REQUEST_KEYS);
  assertSafeUint(`${ctx}.requestId`, request.requestId);
  assertSafeUint(`${ctx}.timestampMs`, request.timestampMs);
  assertSafeUint(`${ctx}.cost`, request.cost);
}

export function initState(config: Config): BucketState {
  validateConfig(config);
  return {
    tokens: Math.min(config.initialTokens, config.capacity),
    lastRefillMs: config.initialTimeMs,
    seenIds: [],
  };
}

export function refill(
  config: Config,
  state: BucketState,
  nowMs: number,
): [number, number] {
  validateConfig(config);
  validateState(state);
  assertSafeUint("nowMs", nowMs);

  if (nowMs <= state.lastRefillMs) {
    return [Math.min(state.tokens, config.capacity), state.lastRefillMs];
  }
  // Use BigInt so elapsed * refillPerMs stays exact above Number.MAX_SAFE_INTEGER before clamping.
  const elapsed = BigInt(nowMs - state.lastRefillMs);
  const gained = elapsed * BigInt(config.refillPerMs);
  const total = BigInt(state.tokens) + gained;
  const cap = BigInt(config.capacity);
  const avail = Number(total < cap ? total : cap);
  return [avail, nowMs];
}

export function step(
  config: Config,
  state: BucketState,
  request: Request,
): [BucketState, Decision] {
  validateConfig(config);
  validateState(state);
  validateRequest(request);

  if (state.seenIds.includes(request.requestId)) {
    return [
      {
        tokens: state.tokens,
        lastRefillMs: state.lastRefillMs,
        seenIds: [...state.seenIds],
      },
      {
        requestId: request.requestId,
        outcome: "duplicate",
        remainingTokens: state.tokens,
        effectiveTimeMs: state.lastRefillMs,
      },
    ];
  }

  const [avail, effectiveTimeMs] = refill(config, state, request.timestampMs);
  if (request.cost <= avail) {
    const remainingTokens = avail - request.cost;
    return [
      {
        tokens: remainingTokens,
        lastRefillMs: effectiveTimeMs,
        seenIds: [...state.seenIds, request.requestId],
      },
      {
        requestId: request.requestId,
        outcome: "allowed",
        remainingTokens,
        effectiveTimeMs,
      },
    ];
  }

  return [
    {
      tokens: avail,
      lastRefillMs: effectiveTimeMs,
      seenIds: [...state.seenIds],
    },
    {
      requestId: request.requestId,
      outcome: "denied",
      remainingTokens: avail,
      effectiveTimeMs,
    },
  ];
}

export function evaluate(input: OracleRequest): OracleResponse {
  assertExactKeys("payload", input, TOP_KEYS);
  validateConfig(input.config);
  if (!Array.isArray(input.requests)) {
    throw new RangeError("payload.requests must be an array");
  }
  for (let i = 0; i < input.requests.length; i += 1) {
    validateRequest(input.requests[i], `requests[${i}]`);
  }

  let state = initState(input.config);
  const decisions: Decision[] = [];
  let allowedCount = 0;
  let deniedCount = 0;
  let duplicateCount = 0;

  for (const request of input.requests) {
    const [nextState, decision] = step(input.config, state, request);
    state = nextState;
    if (decision.outcome === "allowed") {
      allowedCount += 1;
    } else if (decision.outcome === "denied") {
      deniedCount += 1;
    } else {
      duplicateCount += 1;
    }
    decisions.push(decision);
  }

  return {
    finalState: state,
    decisions,
    allowedCount,
    deniedCount,
    duplicateCount,
  };
}

export function evaluateWire(rawJson: string): OracleResponse {
  const parsed = parseStrictUnsignedJson(rawJson);
  return evaluate(parsed as OracleRequest);
}
