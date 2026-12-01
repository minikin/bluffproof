import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "two-phase-commit";

export type Phase = "init" | "preparing" | "committed" | "aborted";

export type EventKind = "startPrepare" | "voteYes" | "voteNo" | "timeout";

export interface Event {
  kind: EventKind;
  participantId: number;
}

export interface CoordinatorState {
  phase: Phase;
  yesVoters: number[];
  noVoters: number[];
  timedOut: boolean;
}

export interface EventDecision {
  kind: EventKind;
  participantId: number;
  applied: boolean;
  phaseAfter: Phase;
  yesCount: number;
}

export interface SpecInput {
  participantCount: number;
  events: Event[];
}

export interface SpecOutput {
  finalState: CoordinatorState;
  decisions: EventDecision[];
  appliedCount: number;
  ignoredCount: number;
}

const TOP_KEYS = ["participantCount", "events"] as const;
const EVENT_KEYS = ["kind", "participantId"] as const;

function assertEventKind(ctx: string, value: unknown): asserts value is EventKind {
  if (
    value !== "startPrepare" &&
    value !== "voteYes" &&
    value !== "voteNo" &&
    value !== "timeout"
  ) {
    throw new RangeError(
      `${ctx}.kind must be 'startPrepare', 'voteYes', 'voteNo', or 'timeout', got ${String(value)}`,
    );
  }
}

function validateInput(input: unknown): asserts input is SpecInput {
  assertExactKeys("payload", input, TOP_KEYS);
  assertSafeUint("participantCount", input.participantCount);
  if (!Array.isArray(input.events)) {
    throw new RangeError("payload.events must be an array");
  }
  assertSafeUint("events.length", input.events.length);
  for (let i = 0; i < input.events.length; i += 1) {
    const ctx = `events[${i}]`;
    const ev: unknown = input.events[i];
    assertExactKeys(ctx, ev, EVENT_KEYS);
    assertEventKind(ctx, ev.kind);
    assertSafeUint(`${ctx}.participantId`, ev.participantId);
  }
}

function initState(): CoordinatorState {
  return {
    phase: "init",
    yesVoters: [],
    noVoters: [],
    timedOut: false,
  };
}

function stepState(
  participantCount: number,
  state: CoordinatorState,
  ev: Event,
): EventDecision {
  const yesLen = state.yesVoters.length;
  if (state.phase === "committed" || state.phase === "aborted") {
    return {
      kind: ev.kind,
      participantId: ev.participantId,
      applied: false,
      phaseAfter: state.phase,
      yesCount: yesLen,
    };
  }

  if (state.phase === "init") {
    if (ev.kind === "startPrepare") {
      state.phase = "preparing";
      return {
        kind: ev.kind,
        participantId: ev.participantId,
        applied: true,
        phaseAfter: "preparing",
        yesCount: yesLen,
      };
    }
    return {
      kind: ev.kind,
      participantId: ev.participantId,
      applied: false,
      phaseAfter: "init",
      yesCount: yesLen,
    };
  }

  if (ev.kind === "startPrepare") {
    return {
      kind: ev.kind,
      participantId: ev.participantId,
      applied: false,
      phaseAfter: "preparing",
      yesCount: yesLen,
    };
  }
  if (ev.kind === "timeout") {
    state.phase = "aborted";
    state.timedOut = true;
    return {
      kind: ev.kind,
      participantId: ev.participantId,
      applied: true,
      phaseAfter: "aborted",
      yesCount: yesLen,
    };
  }
  if (ev.kind === "voteNo") {
    if (ev.participantId < participantCount) {
      if (!state.noVoters.includes(ev.participantId)) {
        state.noVoters.push(ev.participantId);
      }
      state.phase = "aborted";
      return {
        kind: ev.kind,
        participantId: ev.participantId,
        applied: true,
        phaseAfter: "aborted",
        yesCount: yesLen,
      };
    }
    return {
      kind: ev.kind,
      participantId: ev.participantId,
      applied: false,
      phaseAfter: "preparing",
      yesCount: yesLen,
    };
  }

  if (
    ev.participantId < participantCount &&
    !state.yesVoters.includes(ev.participantId)
  ) {
    state.yesVoters.push(ev.participantId);
    const nextYes = state.yesVoters.length;
    if (nextYes === participantCount) {
      state.phase = "committed";
    }
    return {
      kind: ev.kind,
      participantId: ev.participantId,
      applied: true,
      phaseAfter: state.phase,
      yesCount: nextYes,
    };
  }

  return {
    kind: ev.kind,
    participantId: ev.participantId,
    applied: false,
    phaseAfter: "preparing",
    yesCount: yesLen,
  };
}

export function evaluate(input: SpecInput): SpecOutput {
  validateInput(input);
  const state = initState();
  const decisions: EventDecision[] = [];
  let appliedCount = 0;
  let ignoredCount = 0;

  for (const ev of input.events) {
    const dec = stepState(input.participantCount, state, ev);
    if (dec.applied) {
      appliedCount += 1;
    } else {
      ignoredCount += 1;
    }
    decisions.push(dec);
  }

  return {
    finalState: state,
    decisions,
    appliedCount,
    ignoredCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
