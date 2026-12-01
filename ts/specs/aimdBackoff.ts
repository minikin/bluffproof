import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "aimd-backoff";

export type EventKind = "ack" | "loss";

export interface Config {
  minCwnd: number;
  maxCwnd: number;
  initSsthresh: number;
  baseBackoffMs: number;
  maxBackoffMs: number;
}

export interface AimdEvent {
  kind: EventKind;
}

export interface SpecInput {
  config: Config;
  events: AimdEvent[];
}

export interface AimdState {
  cwnd: number;
  ssthresh: number;
  retryCount: number;
  backoffMs: number;
}

export interface StepSnapshot {
  kind: EventKind;
  cwnd: number;
  ssthresh: number;
  retryCount: number;
  backoffMs: number;
}

export interface SpecOutput {
  finalState: AimdState;
  steps: StepSnapshot[];
  ackCount: number;
  lossCount: number;
}

const TOP_KEYS = ["config", "events"] as const;
const CONFIG_KEYS = [
  "minCwnd",
  "maxCwnd",
  "initSsthresh",
  "baseBackoffMs",
  "maxBackoffMs",
] as const;
const EVENT_KEYS = ["kind"] as const;

function validateConfig(config: unknown): asserts config is Config {
  assertExactKeys("config", config, CONFIG_KEYS);
  assertSafeUint("config.minCwnd", config.minCwnd);
  assertSafeUint("config.maxCwnd", config.maxCwnd);
  assertSafeUint("config.initSsthresh", config.initSsthresh);
  assertSafeUint("config.baseBackoffMs", config.baseBackoffMs);
  assertSafeUint("config.maxBackoffMs", config.maxBackoffMs);
}

function validateEvent(ev: unknown, ctx: string): asserts ev is AimdEvent {
  assertExactKeys(ctx, ev, EVENT_KEYS);
  if (ev.kind !== "ack" && ev.kind !== "loss") {
    throw new RangeError(
      `${ctx}.kind must be 'ack' or 'loss', got ${String(ev.kind)}`,
    );
  }
}

function loCwnd(config: Config): number {
  return Math.min(config.minCwnd, config.maxCwnd);
}

function loBackoff(config: Config): number {
  return Math.min(config.baseBackoffMs, config.maxBackoffMs);
}

function initState(config: Config): AimdState {
  return {
    cwnd: loCwnd(config),
    ssthresh: config.initSsthresh,
    retryCount: 0,
    backoffMs: 0,
  };
}

function stepState(
  config: Config,
  state: AimdState,
  ev: AimdEvent,
): AimdState {
  if (ev.kind === "ack") {
    let nextCwnd: number;
    if (state.cwnd < state.ssthresh) {
      const doubled = state.cwnd === 0 ? 1n : BigInt(state.cwnd) * 2n;
      const ssthreshBig = BigInt(state.ssthresh);
      const maxBig = BigInt(config.maxCwnd);
      const minWithSs = doubled < ssthreshBig ? doubled : ssthreshBig;
      nextCwnd = Number(minWithSs < maxBig ? minWithSs : maxBig);
    } else {
      const incremented = BigInt(state.cwnd) + 1n;
      const maxBig = BigInt(config.maxCwnd);
      nextCwnd = Number(incremented < maxBig ? incremented : maxBig);
    }
    return {
      cwnd: nextCwnd,
      ssthresh: state.ssthresh,
      retryCount: 0,
      backoffMs: 0,
    };
  }

  const lo = loCwnd(config);
  const nextSsthresh = Math.max(lo, Math.floor(state.cwnd / 2));
  let nextBackoff: number;
  if (state.retryCount === 0) {
    nextBackoff = loBackoff(config);
  } else {
    const doubled = BigInt(state.backoffMs) * 2n;
    const maxBig = BigInt(config.maxBackoffMs);
    nextBackoff = Number(doubled < maxBig ? doubled : maxBig);
  }
  return {
    cwnd: lo,
    ssthresh: nextSsthresh,
    retryCount: state.retryCount + 1,
    backoffMs: nextBackoff,
  };
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  validateConfig(input.config);
  if (!Array.isArray(input.events)) {
    throw new RangeError("payload.events must be an array");
  }
  for (let i = 0; i < input.events.length; i += 1) {
    validateEvent(input.events[i], `events[${i}]`);
  }

  let state = initState(input.config);
  const steps: StepSnapshot[] = [];
  let ackCount = 0;
  let lossCount = 0;

  for (const ev of input.events) {
    state = stepState(input.config, state, ev);
    if (ev.kind === "ack") {
      ackCount += 1;
    } else {
      lossCount += 1;
    }
    steps.push({
      kind: ev.kind,
      cwnd: state.cwnd,
      ssthresh: state.ssthresh,
      retryCount: state.retryCount,
      backoffMs: state.backoffMs,
    });
  }

  return {
    finalState: state,
    steps,
    ackCount,
    lossCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
