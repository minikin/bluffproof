import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "snowflake-id";

export const MAX_REL_TS = 34_359_738_367;
export const MAX_WORKER_ID = 255;
export const MAX_SEQ_CAP = 1_023;
const WORKER_SHIFT = 1_024n;
const TS_SHIFT = 262_144n;

export interface Config {
  epochMs: number;
  workerId: number;
  initialTimeMs: number;
  maxSeq: number;
}

export interface AllocRequest {
  requestId: number;
  timestampMs: number;
}

export type AllocOutcome = "allocated" | "overflow";

export interface AllocDecision {
  requestId: number;
  outcome: AllocOutcome;
  id: number;
  timestampMs: number;
  seq: number;
}

export interface AllocatorState {
  workerId: number;
  maxSeq: number;
  nextMs: number;
  nextSeq: number;
  exhausted: boolean;
}

export interface SpecInput {
  config: Config;
  requests: AllocRequest[];
}

export interface SpecOutput {
  finalState: AllocatorState;
  decisions: AllocDecision[];
  allocatedCount: number;
  overflowCount: number;
}

const TOP_KEYS = ["config", "requests"] as const;
const CONFIG_KEYS = ["epochMs", "workerId", "initialTimeMs", "maxSeq"] as const;
const REQUEST_KEYS = ["requestId", "timestampMs"] as const;

function validateConfig(config: unknown): asserts config is Config {
  assertExactKeys("config", config, CONFIG_KEYS);
  assertSafeUint("config.epochMs", config.epochMs);
  assertSafeUint("config.workerId", config.workerId);
  assertSafeUint("config.initialTimeMs", config.initialTimeMs);
  assertSafeUint("config.maxSeq", config.maxSeq);
}

function validateRequest(req: unknown, ctx: string): asserts req is AllocRequest {
  assertExactKeys(ctx, req, REQUEST_KEYS);
  assertSafeUint(`${ctx}.requestId`, req.requestId);
  assertSafeUint(`${ctx}.timestampMs`, req.timestampMs);
}

export function initState(config: Config): AllocatorState {
  validateConfig(config);
  return {
    workerId: Math.min(config.workerId, MAX_WORKER_ID),
    maxSeq: Math.min(config.maxSeq, MAX_SEQ_CAP),
    nextMs: Math.max(config.initialTimeMs, config.epochMs),
    nextSeq: 0,
    exhausted: false,
  };
}

export function packId(relTs: number, workerId: number, seq: number): number {
  return Number(
    BigInt(relTs) * TS_SHIFT + BigInt(workerId) * WORKER_SHIFT + BigInt(seq),
  );
}

export function step(
  config: Config,
  state: AllocatorState,
  req: AllocRequest,
): [AllocatorState, AllocDecision] {
  if (state.exhausted) {
    return [
      { ...state },
      {
        requestId: req.requestId,
        outcome: "overflow",
        id: 0,
        timestampMs: state.nextMs,
        seq: state.nextSeq,
      },
    ];
  }

  const minAllowedMs = Math.max(state.nextMs, config.epochMs);
  const candMs = Math.max(minAllowedMs, req.timestampMs);
  const candSeq = candMs === state.nextMs ? state.nextSeq : 0;
  const relTs = candMs - config.epochMs;

  if (relTs <= MAX_REL_TS && candSeq <= state.maxSeq) {
    const newId = packId(relTs, state.workerId, candSeq);
    let nextState: AllocatorState;
    if (candSeq < state.maxSeq) {
      nextState = {
        ...state,
        nextMs: candMs,
        nextSeq: candSeq + 1,
        exhausted: false,
      };
    } else if (candMs < MAX_SAFE_INT && relTs < MAX_REL_TS) {
      nextState = {
        ...state,
        nextMs: candMs + 1,
        nextSeq: 0,
        exhausted: false,
      };
    } else {
      nextState = {
        ...state,
        nextMs: candMs,
        nextSeq: candSeq,
        exhausted: true,
      };
    }
    return [
      nextState,
      {
        requestId: req.requestId,
        outcome: "allocated",
        id: newId,
        timestampMs: candMs,
        seq: candSeq,
      },
    ];
  }

  return [
    { ...state },
    {
      requestId: req.requestId,
      outcome: "overflow",
      id: 0,
      timestampMs: candMs,
      seq: candSeq,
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

  let state = initState(input.config);
  const decisions: AllocDecision[] = [];
  let allocatedCount = 0;
  let overflowCount = 0;

  for (const req of input.requests) {
    const [nextState, decision] = step(input.config, state, req);
    state = nextState;
    if (decision.outcome === "allocated") {
      allocatedCount += 1;
    } else {
      overflowCount += 1;
    }
    decisions.push(decision);
  }

  return {
    finalState: state,
    decisions,
    allocatedCount,
    overflowCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
