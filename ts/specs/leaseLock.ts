import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "lease-lock";

export type LeaseOpKind = "acquire" | "renew" | "release";
export type LeaseOutcome = "acquired" | "renewed" | "released" | "rejected";

export interface LeaseOp {
  op: LeaseOpKind;
  clientId: number;
  nowMs: number;
  ttlMs: number;
}

export interface LeaseState {
  held: boolean;
  ownerId: number;
  fenceToken: number;
  expiresAtMs: number;
  lastTimeMs: number;
}

export interface LeaseDecision {
  op: LeaseOpKind;
  clientId: number;
  outcome: LeaseOutcome;
  held: boolean;
  ownerId: number;
  fenceToken: number;
  expiresAtMs: number;
  effectiveTimeMs: number;
}

export interface SpecInput {
  operations: LeaseOp[];
}

export interface SpecOutput {
  finalState: LeaseState;
  decisions: LeaseDecision[];
  acquiredCount: number;
  renewedCount: number;
  releasedCount: number;
  rejectedCount: number;
}

const TOP_KEYS = ["operations"] as const;
const OP_KEYS = ["op", "clientId", "nowMs", "ttlMs"] as const;
const VALID_OPS = new Set<string>(["acquire", "renew", "release"]);

function validateOp(op: unknown, ctx: string): asserts op is LeaseOp {
  assertExactKeys(ctx, op, OP_KEYS);
  if (typeof op.op !== "string" || !VALID_OPS.has(op.op)) {
    throw new RangeError(`${ctx}.op must be acquire, renew, or release`);
  }
  assertSafeUint(`${ctx}.clientId`, op.clientId);
  assertSafeUint(`${ctx}.nowMs`, op.nowMs);
  assertSafeUint(`${ctx}.ttlMs`, op.ttlMs);
}

export function initState(): LeaseState {
  return {
    held: false,
    ownerId: 0,
    fenceToken: 0,
    expiresAtMs: 0,
    lastTimeMs: 0,
  };
}

function normalizeState(state: LeaseState, nowMs: number): LeaseState {
  const effNowMs = Math.max(state.lastTimeMs, nowMs);
  if (state.held && state.expiresAtMs <= effNowMs) {
    return {
      held: false,
      ownerId: 0,
      fenceToken: state.fenceToken,
      expiresAtMs: 0,
      lastTimeMs: effNowMs,
    };
  }
  return {
    held: state.held,
    ownerId: state.ownerId,
    fenceToken: state.fenceToken,
    expiresAtMs: state.expiresAtMs,
    lastTimeMs: effNowMs,
  };
}

function makeDecision(
  op: LeaseOp,
  outcome: LeaseOutcome,
  state: LeaseState,
): LeaseDecision {
  return {
    op: op.op,
    clientId: op.clientId,
    outcome,
    held: state.held,
    ownerId: state.ownerId,
    fenceToken: state.fenceToken,
    expiresAtMs: state.expiresAtMs,
    effectiveTimeMs: state.lastTimeMs,
  };
}

function clampedExpiry(effNowMs: number, ttlMs: number): number {
  const sum = BigInt(effNowMs) + BigInt(ttlMs);
  const cap = BigInt(MAX_SAFE_INT);
  return Number(sum < cap ? sum : cap);
}

export function step(state: LeaseState, op: LeaseOp): [LeaseState, LeaseDecision] {
  const base = normalizeState(state, op.nowMs);
  const effNowMs = base.lastTimeMs;
  const nextExpires = clampedExpiry(effNowMs, op.ttlMs);

  if (op.op === "acquire") {
    if (!base.held && effNowMs < nextExpires) {
      const nextState: LeaseState = {
        held: true,
        ownerId: op.clientId,
        fenceToken: base.fenceToken + 1,
        expiresAtMs: nextExpires,
        lastTimeMs: effNowMs,
      };
      return [nextState, makeDecision(op, "acquired", nextState)];
    }
    return [base, makeDecision(op, "rejected", base)];
  }

  if (op.op === "renew") {
    if (base.held && base.ownerId === op.clientId && effNowMs < nextExpires) {
      const nextState: LeaseState = {
        held: true,
        ownerId: base.ownerId,
        fenceToken: base.fenceToken,
        expiresAtMs: nextExpires,
        lastTimeMs: effNowMs,
      };
      return [nextState, makeDecision(op, "renewed", nextState)];
    }
    return [base, makeDecision(op, "rejected", base)];
  }

  if (base.held && base.ownerId === op.clientId) {
    const nextState: LeaseState = {
      held: false,
      ownerId: 0,
      fenceToken: base.fenceToken,
      expiresAtMs: 0,
      lastTimeMs: effNowMs,
    };
    return [nextState, makeDecision(op, "released", nextState)];
  }
  return [base, makeDecision(op, "rejected", base)];
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  if (!Array.isArray(input.operations)) {
    throw new RangeError("payload.operations must be an array");
  }
  for (let i = 0; i < input.operations.length; i += 1) {
    validateOp(input.operations[i], `operations[${i}]`);
  }

  let state = initState();
  const decisions: LeaseDecision[] = [];
  let acquiredCount = 0;
  let renewedCount = 0;
  let releasedCount = 0;
  let rejectedCount = 0;

  for (const op of input.operations) {
    const [nextState, decision] = step(state, op);
    state = nextState;
    if (decision.outcome === "acquired") {
      acquiredCount += 1;
    } else if (decision.outcome === "renewed") {
      renewedCount += 1;
    } else if (decision.outcome === "released") {
      releasedCount += 1;
    } else {
      rejectedCount += 1;
    }
    decisions.push(decision);
  }

  return {
    finalState: state,
    decisions,
    acquiredCount,
    renewedCount,
    releasedCount,
    rejectedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
