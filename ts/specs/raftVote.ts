import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "raft-vote";

export interface VoterState {
  currentTerm: number;
  votedFor: number | null;
  lastLogTerm: number;
  lastLogIndex: number;
}

export interface RequestVote {
  term: number;
  candidateId: number;
  lastLogTerm: number;
  lastLogIndex: number;
}

export type DenialReason = "none" | "staleTerm" | "alreadyVoted" | "staleLog";

export interface VoteDecision {
  requestTerm: number;
  candidateId: number;
  responseTerm: number;
  voteGranted: boolean;
  reason: DenialReason;
  votedForAfter: number | null;
}

export interface SpecInput {
  initialState: VoterState;
  requests: RequestVote[];
}

export interface SpecOutput {
  finalState: VoterState;
  decisions: VoteDecision[];
  grantedCount: number;
  deniedCount: number;
}

const TOP_KEYS = ["initialState", "requests"] as const;
const STATE_KEYS = [
  "currentTerm",
  "votedFor",
  "lastLogTerm",
  "lastLogIndex",
] as const;
const REQUEST_KEYS = [
  "term",
  "candidateId",
  "lastLogTerm",
  "lastLogIndex",
] as const;

function validateVoterState(state: unknown): asserts state is VoterState {
  assertExactKeys("initialState", state, STATE_KEYS);
  assertSafeUint("initialState.currentTerm", state.currentTerm);
  if (state.votedFor !== null) {
    assertSafeUint("initialState.votedFor", state.votedFor);
  }
  assertSafeUint("initialState.lastLogTerm", state.lastLogTerm);
  assertSafeUint("initialState.lastLogIndex", state.lastLogIndex);
}

function validateRequest(req: unknown, ctx: string): asserts req is RequestVote {
  assertExactKeys(ctx, req, REQUEST_KEYS);
  assertSafeUint(`${ctx}.term`, req.term);
  assertSafeUint(`${ctx}.candidateId`, req.candidateId);
  assertSafeUint(`${ctx}.lastLogTerm`, req.lastLogTerm);
  assertSafeUint(`${ctx}.lastLogIndex`, req.lastLogIndex);
}

function validateInput(input: unknown): asserts input is SpecInput {
  assertExactKeys("payload", input, TOP_KEYS);
  validateVoterState(input.initialState);
  if (!Array.isArray(input.requests)) {
    throw new RangeError("payload.requests must be an array");
  }
  assertSafeUint("requests.length", input.requests.length);
  for (let i = 0; i < input.requests.length; i += 1) {
    validateRequest(input.requests[i], `requests[${i}]`);
  }
}

function isLogUpToDate(state: VoterState, req: RequestVote): boolean {
  return (
    req.lastLogTerm > state.lastLogTerm ||
    (req.lastLogTerm === state.lastLogTerm &&
      req.lastLogIndex >= state.lastLogIndex)
  );
}

function canVoteFor(state: VoterState, candidateId: number): boolean {
  return state.votedFor === null || state.votedFor === candidateId;
}

function stepInTerm(
  state: VoterState,
  req: RequestVote,
): [VoterState, VoteDecision] {
  if (!canVoteFor(state, req.candidateId)) {
    return [
      { ...state },
      {
        requestTerm: req.term,
        candidateId: req.candidateId,
        responseTerm: state.currentTerm,
        voteGranted: false,
        reason: "alreadyVoted",
        votedForAfter: state.votedFor,
      },
    ];
  }
  if (!isLogUpToDate(state, req)) {
    return [
      { ...state },
      {
        requestTerm: req.term,
        candidateId: req.candidateId,
        responseTerm: state.currentTerm,
        voteGranted: false,
        reason: "staleLog",
        votedForAfter: state.votedFor,
      },
    ];
  }
  const nextState: VoterState = {
    ...state,
    votedFor: req.candidateId,
  };
  return [
    nextState,
    {
      requestTerm: req.term,
      candidateId: req.candidateId,
      responseTerm: nextState.currentTerm,
      voteGranted: true,
      reason: "none",
      votedForAfter: nextState.votedFor,
    },
  ];
}

function step(state: VoterState, req: RequestVote): [VoterState, VoteDecision] {
  if (req.term < state.currentTerm) {
    return [
      { ...state },
      {
        requestTerm: req.term,
        candidateId: req.candidateId,
        responseTerm: state.currentTerm,
        voteGranted: false,
        reason: "staleTerm",
        votedForAfter: state.votedFor,
      },
    ];
  }
  const steppedDown: VoterState =
    req.term > state.currentTerm
      ? {
          currentTerm: req.term,
          votedFor: null,
          lastLogTerm: state.lastLogTerm,
          lastLogIndex: state.lastLogIndex,
        }
      : { ...state };
  return stepInTerm(steppedDown, req);
}

export function evaluate(input: SpecInput): SpecOutput {
  validateInput(input);
  let state: VoterState = { ...input.initialState };
  const decisions: VoteDecision[] = [];
  let grantedCount = 0;
  let deniedCount = 0;

  for (const req of input.requests) {
    const [nextState, dec] = step(state, req);
    state = nextState;
    if (dec.voteGranted) {
      grantedCount += 1;
    } else {
      deniedCount += 1;
    }
    decisions.push(dec);
  }

  return {
    finalState: state,
    decisions,
    grantedCount,
    deniedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
