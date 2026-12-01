import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "circuit-breaker";

export type EventKind = "probe" | "success" | "failure";
export type BreakerState = "closed" | "open" | "halfOpen";

export interface Config {
  failureThreshold: number;
  openTimeoutMs: number;
  halfOpenSuccesses: number;
}

export interface BreakerEvent {
  kind: EventKind;
  timestampMs: number;
}

export interface SpecInput {
  config: Config;
  events: BreakerEvent[];
}

export interface Decision {
  kind: EventKind;
  effectiveTimeMs: number;
  allowed: boolean;
  stateAfter: BreakerState;
  consecutiveFailures: number;
  halfOpenSuccesses: number;
}

export interface BreakerSnapshot {
  state: BreakerState;
  consecutiveFailures: number;
  halfOpenSuccesses: number;
  openedAtMs: number;
  lastTimestampMs: number;
}

export interface SpecOutput {
  finalState: BreakerSnapshot;
  decisions: Decision[];
  allowedCount: number;
  rejectedCount: number;
  tripCount: number;
  recoveryCount: number;
}

const TOP_KEYS = ["config", "events"] as const;
const CONFIG_KEYS = [
  "failureThreshold",
  "openTimeoutMs",
  "halfOpenSuccesses",
] as const;
const EVENT_KEYS = ["kind", "timestampMs"] as const;

function validateConfig(config: unknown): asserts config is Config {
  assertExactKeys("config", config, CONFIG_KEYS);
  assertSafeUint("config.failureThreshold", config.failureThreshold);
  assertSafeUint("config.openTimeoutMs", config.openTimeoutMs);
  assertSafeUint("config.halfOpenSuccesses", config.halfOpenSuccesses);
}

function validateEvent(
  ev: unknown,
  ctx: string,
): asserts ev is BreakerEvent {
  assertExactKeys(ctx, ev, EVENT_KEYS);
  if (ev.kind !== "probe" && ev.kind !== "success" && ev.kind !== "failure") {
    throw new RangeError(
      `${ctx}.kind must be 'probe', 'success', or 'failure', got ${String(ev.kind)}`,
    );
  }
  assertSafeUint(`${ctx}.timestampMs`, ev.timestampMs);
}

function effFailureThreshold(config: Config): number {
  return config.failureThreshold === 0 ? 1 : config.failureThreshold;
}

function effHalfOpenSuccesses(config: Config): number {
  return config.halfOpenSuccesses === 0 ? 1 : config.halfOpenSuccesses;
}

function initState(): BreakerSnapshot {
  return {
    state: "closed",
    consecutiveFailures: 0,
    halfOpenSuccesses: 0,
    openedAtMs: 0,
    lastTimestampMs: 0,
  };
}

function advanceCooldown(
  config: Config,
  state: BreakerSnapshot,
  nowMs: number,
): BreakerSnapshot {
  const effTime = Math.max(state.lastTimestampMs, nowMs);
  if (state.state === "open") {
    if (
      BigInt(state.openedAtMs) + BigInt(config.openTimeoutMs) <=
      BigInt(effTime)
    ) {
      return {
        state: "halfOpen",
        consecutiveFailures: 0,
        halfOpenSuccesses: 0,
        openedAtMs: 0,
        lastTimestampMs: effTime,
      };
    }
  }
  return {
    state: state.state,
    consecutiveFailures: state.consecutiveFailures,
    halfOpenSuccesses: state.halfOpenSuccesses,
    openedAtMs: state.openedAtMs,
    lastTimestampMs: effTime,
  };
}

function mkDecision(
  kind: EventKind,
  effectiveTimeMs: number,
  allowed: boolean,
  st: BreakerSnapshot,
): Decision {
  return {
    kind,
    effectiveTimeMs,
    allowed,
    stateAfter: st.state,
    consecutiveFailures: st.consecutiveFailures,
    halfOpenSuccesses: st.halfOpenSuccesses,
  };
}

function step(
  config: Config,
  state: BreakerSnapshot,
  ev: BreakerEvent,
): [BreakerSnapshot, Decision, boolean, boolean] {
  const pre = advanceCooldown(config, state, ev.timestampMs);
  const effTime = pre.lastTimestampMs;
  if (pre.state === "open") {
    return [pre, mkDecision(ev.kind, effTime, false, pre), false, false];
  }

  if (pre.state === "closed") {
    if (ev.kind === "probe") {
      return [pre, mkDecision(ev.kind, effTime, true, pre), false, false];
    }
    if (ev.kind === "success") {
      const next: BreakerSnapshot = {
        state: "closed",
        consecutiveFailures: 0,
        halfOpenSuccesses: 0,
        openedAtMs: 0,
        lastTimestampMs: effTime,
      };
      return [next, mkDecision(ev.kind, effTime, true, next), false, false];
    }
    const nextFailures = pre.consecutiveFailures + 1;
    if (nextFailures >= effFailureThreshold(config)) {
      const next: BreakerSnapshot = {
        state: "open",
        consecutiveFailures: 0,
        halfOpenSuccesses: 0,
        openedAtMs: effTime,
        lastTimestampMs: effTime,
      };
      return [next, mkDecision(ev.kind, effTime, true, next), true, false];
    }
    const next: BreakerSnapshot = {
      state: "closed",
      consecutiveFailures: nextFailures,
      halfOpenSuccesses: 0,
      openedAtMs: 0,
      lastTimestampMs: effTime,
    };
    return [next, mkDecision(ev.kind, effTime, true, next), false, false];
  }

  if (ev.kind === "probe") {
    return [pre, mkDecision(ev.kind, effTime, true, pre), false, false];
  }
  if (ev.kind === "success") {
    const nextSuccesses = pre.halfOpenSuccesses + 1;
    if (nextSuccesses >= effHalfOpenSuccesses(config)) {
      const next: BreakerSnapshot = {
        state: "closed",
        consecutiveFailures: 0,
        halfOpenSuccesses: 0,
        openedAtMs: 0,
        lastTimestampMs: effTime,
      };
      return [next, mkDecision(ev.kind, effTime, true, next), false, true];
    }
    const next: BreakerSnapshot = {
      state: "halfOpen",
      consecutiveFailures: 0,
      halfOpenSuccesses: nextSuccesses,
      openedAtMs: 0,
      lastTimestampMs: effTime,
    };
    return [next, mkDecision(ev.kind, effTime, true, next), false, false];
  }
  const next: BreakerSnapshot = {
    state: "open",
    consecutiveFailures: 0,
    halfOpenSuccesses: 0,
    openedAtMs: effTime,
    lastTimestampMs: effTime,
  };
  return [next, mkDecision(ev.kind, effTime, true, next), true, false];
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

  let state = initState();
  const decisions: Decision[] = [];
  let allowedCount = 0;
  let rejectedCount = 0;
  let tripCount = 0;
  let recoveryCount = 0;

  for (const ev of input.events) {
    const [nextState, decision, tripped, recovered] = step(
      input.config,
      state,
      ev,
    );
    state = nextState;
    if (decision.allowed) {
      allowedCount += 1;
    } else {
      rejectedCount += 1;
    }
    if (tripped) {
      tripCount += 1;
    }
    if (recovered) {
      recoveryCount += 1;
    }
    decisions.push(decision);
  }

  return {
    finalState: state,
    decisions,
    allowedCount,
    rejectedCount,
    tripCount,
    recoveryCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
