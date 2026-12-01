import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "totp-window";

export type VerifyReason =
  | "accepted"
  | "invalidConfig"
  | "outOfWindow"
  | "replay";

export interface Config {
  stepSec: number;
  windowSteps: number;
  lastAcceptedStep: number;
}

export interface TotpAttempt {
  nowSec: number;
  candidateStep: number;
}

export interface TotpState {
  lastAcceptedStep: number;
}

export interface AttemptDecision {
  nowSec: number;
  currentStep: number;
  candidateStep: number;
  windowStart: number;
  windowEnd: number;
  absDrift: number;
  accepted: boolean;
  reason: VerifyReason;
  lastAcceptedStepAfter: number;
}

export interface SpecInput {
  config: Config;
  attempts: TotpAttempt[];
}

export interface SpecOutput {
  finalState: TotpState;
  decisions: AttemptDecision[];
  acceptedCount: number;
  rejectedCount: number;
}

const TOP_KEYS = ["config", "attempts"] as const;
const CONFIG_KEYS = ["stepSec", "windowSteps", "lastAcceptedStep"] as const;
const ATTEMPT_KEYS = ["nowSec", "candidateStep"] as const;
const MAX_SAFE_BIG = BigInt(MAX_SAFE_INT);

function validateInput(input: unknown): asserts input is SpecInput {
  assertExactKeys("payload", input, TOP_KEYS);
  assertExactKeys("config", input.config, CONFIG_KEYS);
  assertSafeUint("config.stepSec", input.config.stepSec);
  assertSafeUint("config.windowSteps", input.config.windowSteps);
  assertSafeUint("config.lastAcceptedStep", input.config.lastAcceptedStep);
  if (!Array.isArray(input.attempts)) {
    throw new RangeError("payload.attempts must be an array");
  }
  assertSafeUint("attempts.length", input.attempts.length);
  for (let i = 0; i < input.attempts.length; i += 1) {
    const ctx = `attempts[${i}]`;
    const attempt = input.attempts[i];
    assertExactKeys(ctx, attempt, ATTEMPT_KEYS);
    assertSafeUint(`${ctx}.nowSec`, attempt.nowSec);
    assertSafeUint(`${ctx}.candidateStep`, attempt.candidateStep);
  }
}

function step(
  cfg: Config,
  state: TotpState,
  attempt: TotpAttempt,
): [TotpState, AttemptDecision] {
  if (cfg.stepSec === 0) {
    return [
      { ...state },
      {
        nowSec: attempt.nowSec,
        currentStep: 0,
        candidateStep: attempt.candidateStep,
        windowStart: 0,
        windowEnd: 0,
        absDrift: 0,
        accepted: false,
        reason: "invalidConfig",
        lastAcceptedStepAfter: state.lastAcceptedStep,
      },
    ];
  }

  const currentStep = Math.floor(attempt.nowSec / cfg.stepSec);
  const windowStart = Math.max(0, currentStep - cfg.windowSteps);
  const windowEndExact = BigInt(currentStep) + BigInt(cfg.windowSteps);
  const windowEnd = Number(
    windowEndExact > MAX_SAFE_BIG ? MAX_SAFE_BIG : windowEndExact,
  );
  const absDrift = Math.abs(attempt.candidateStep - currentStep);
  const inWindow =
    attempt.candidateStep >= windowStart &&
    BigInt(attempt.candidateStep) <= windowEndExact;

  if (!inWindow) {
    return [
      { ...state },
      {
        nowSec: attempt.nowSec,
        currentStep,
        candidateStep: attempt.candidateStep,
        windowStart,
        windowEnd,
        absDrift,
        accepted: false,
        reason: "outOfWindow",
        lastAcceptedStepAfter: state.lastAcceptedStep,
      },
    ];
  }

  if (attempt.candidateStep <= state.lastAcceptedStep) {
    return [
      { ...state },
      {
        nowSec: attempt.nowSec,
        currentStep,
        candidateStep: attempt.candidateStep,
        windowStart,
        windowEnd,
        absDrift,
        accepted: false,
        reason: "replay",
        lastAcceptedStepAfter: state.lastAcceptedStep,
      },
    ];
  }

  const nextState: TotpState = { lastAcceptedStep: attempt.candidateStep };
  return [
    nextState,
    {
      nowSec: attempt.nowSec,
      currentStep,
      candidateStep: attempt.candidateStep,
      windowStart,
      windowEnd,
      absDrift,
      accepted: true,
      reason: "accepted",
      lastAcceptedStepAfter: attempt.candidateStep,
    },
  ];
}

export function evaluate(input: SpecInput): SpecOutput {
  validateInput(input);
  let state: TotpState = { lastAcceptedStep: input.config.lastAcceptedStep };
  const decisions: AttemptDecision[] = [];
  let acceptedCount = 0;
  let rejectedCount = 0;

  for (const attempt of input.attempts) {
    const [nextState, dec] = step(input.config, state, attempt);
    state = nextState;
    if (dec.accepted) {
      acceptedCount += 1;
    } else {
      rejectedCount += 1;
    }
    decisions.push(dec);
  }

  return {
    finalState: state,
    decisions,
    acceptedCount,
    rejectedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
