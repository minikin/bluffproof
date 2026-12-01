import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "leaky-bucket";

export interface Config {
  capacity: number;
  leakPerMs: number;
  initialTimeMs: number;
}

export interface Op {
  id: number;
  timestampMs: number;
  amount: number;
}

export type Outcome = "accepted" | "overflow";

export interface BucketState {
  queue: number;
  lastLeakMs: number;
}

export interface Decision {
  id: number;
  outcome: Outcome;
  queueAfter: number;
  effectiveTimeMs: number;
}

export interface SpecInput {
  config: Config;
  ops: Op[];
}

export interface SpecOutput {
  finalState: BucketState;
  decisions: Decision[];
  acceptedCount: number;
  overflowCount: number;
}

const TOP_KEYS = ["config", "ops"] as const;
const CONFIG_KEYS = ["capacity", "leakPerMs", "initialTimeMs"] as const;
const OP_KEYS = ["id", "timestampMs", "amount"] as const;

function validateConfig(config: unknown): asserts config is Config {
  assertExactKeys("config", config, CONFIG_KEYS);
  assertSafeUint("config.capacity", config.capacity);
  assertSafeUint("config.leakPerMs", config.leakPerMs);
  assertSafeUint("config.initialTimeMs", config.initialTimeMs);
}

function validateOp(op: unknown, ctx = "op"): asserts op is Op {
  assertExactKeys(ctx, op, OP_KEYS);
  assertSafeUint(`${ctx}.id`, op.id);
  assertSafeUint(`${ctx}.timestampMs`, op.timestampMs);
  assertSafeUint(`${ctx}.amount`, op.amount);
}

export function initState(config: Config): BucketState {
  validateConfig(config);
  return {
    queue: 0,
    lastLeakMs: config.initialTimeMs,
  };
}

export function drain(
  config: Config,
  state: BucketState,
  nowMs: number,
): [number, number] {
  if (nowMs <= state.lastLeakMs) {
    return [state.queue, state.lastLeakMs];
  }
  // Use BigInt so elapsed * leakPerMs does not lose precision above Number.MAX_SAFE_INTEGER.
  const elapsed = BigInt(nowMs - state.lastLeakMs);
  const leaked = elapsed * BigInt(config.leakPerMs);
  const queueBig = BigInt(state.queue);
  const drained = queueBig > leaked ? Number(queueBig - leaked) : 0;
  return [drained, nowMs];
}

export function step(
  config: Config,
  state: BucketState,
  op: Op,
): [BucketState, Decision] {
  const [drained, effectiveTimeMs] = drain(config, state, op.timestampMs);
  const candidate = BigInt(drained) + BigInt(op.amount);
  if (candidate <= BigInt(config.capacity)) {
    const queueAfter = drained + op.amount;
    return [
      { queue: queueAfter, lastLeakMs: effectiveTimeMs },
      { id: op.id, outcome: "accepted", queueAfter, effectiveTimeMs },
    ];
  }
  return [
    { queue: drained, lastLeakMs: effectiveTimeMs },
    { id: op.id, outcome: "overflow", queueAfter: drained, effectiveTimeMs },
  ];
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  validateConfig(input.config);
  if (!Array.isArray(input.ops)) {
    throw new RangeError("payload.ops must be an array");
  }
  for (let i = 0; i < input.ops.length; i += 1) {
    validateOp(input.ops[i], `ops[${i}]`);
  }

  let state = initState(input.config);
  const decisions: Decision[] = [];
  let acceptedCount = 0;
  let overflowCount = 0;

  for (const op of input.ops) {
    const [nextState, decision] = step(input.config, state, op);
    state = nextState;
    if (decision.outcome === "accepted") {
      acceptedCount += 1;
    } else {
      overflowCount += 1;
    }
    decisions.push(decision);
  }

  return {
    finalState: state,
    decisions,
    acceptedCount,
    overflowCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
