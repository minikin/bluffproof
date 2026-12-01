# Spec 15: Raft Leader Election Vote Safety

- **Status:** Draft
- **Target Languages:** Lean 4, Rust, TypeScript, Python
- **Wire Contract:** Unsigned safe integers (`0 .. 9007199254740991`) and `camelCase` JSON keys

## Context

A Raft server handling `RequestVote` RPCs must uphold the Election Safety property: at most one candidate can win a vote from a given server in any single term, and votes go only to candidates whose logs are at least as up to date as the voter's own log.

## Wire Contract

All numeric wire values are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Keys use `camelCase`:

- `VoterState`: `{ "currentTerm": uint, "votedFor": uint | null, "lastLogTerm": uint, "lastLogIndex": uint }`
- `RequestVote`: `{ "term": uint, "candidateId": uint, "lastLogTerm": uint, "lastLogIndex": uint }`
- `DenialReason`: `"none" | "staleTerm" | "alreadyVoted" | "staleLog"`
- `VoteDecision`: `{ "requestTerm": uint, "candidateId": uint, "responseTerm": uint, "voteGranted": bool, "reason": DenialReason, "votedForAfter": uint | null }`
- `SpecInput`: `{ "initialState": VoterState, "requests": RequestVote[] }`
- `SpecOutput`: `{ "finalState": VoterState, "decisions": VoteDecision[], "grantedCount": uint, "deniedCount": uint }`

## Rules

- **Rule 1:** If `request.term < state.currentTerm`, deny with `voteGranted = false`, `reason = "staleTerm"`, `responseTerm = state.currentTerm`, and keep `state` unchanged.
- **Rule 2:** If `request.term > state.currentTerm`, update `currentTerm = request.term` and reset `votedFor = null` (follower step-down) before checking eligibility, keeping `lastLogTerm` and `lastLogIndex` unchanged.
- **Rule 3:** After term update, if `votedFor` is `some id` with `id != request.candidateId`, deny with `voteGranted = false` and `reason = "alreadyVoted"`, leaving `votedFor = some id`.
- **Rule 4:** Candidate log `(request.lastLogTerm, request.lastLogIndex)` is up to date relative to `(state.lastLogTerm, state.lastLogIndex)` iff `request.lastLogTerm > state.lastLogTerm` or `request.lastLogTerm == state.lastLogTerm && request.lastLogIndex >= state.lastLogIndex`. If the log is stale, deny with `voteGranted = false` and `reason = "staleLog"` while preserving the stepped-down `currentTerm` and `votedFor`.
- **Rule 5:** Otherwise grant the vote by setting `votedFor = some request.candidateId`. Emit `voteGranted = true` with `reason = "none"`, `responseTerm = request.term`, and `votedForAfter = request.candidateId`.
- **Rule 6:** Across any sequence of requests, `currentTerm` is monotonically non-decreasing while `lastLogTerm` and `lastLogIndex` stay invariant. Any two granted decisions with equal `responseTerm` share the same `candidateId`, and `grantedCount + deniedCount == requests.length`.

## Acceptance Scenarios

### Scenario 1: Same-term exclusion, idempotent retry, and step-down on higher term

- **Given** `initialState = { currentTerm: 2, votedFor: null, lastLogTerm: 2, lastLogIndex: 5 }`
- **When** evaluating:
  1. `{ term: 1, candidateId: 10, lastLogTerm: 3, lastLogIndex: 1 }`
  2. `{ term: 2, candidateId: 11, lastLogTerm: 2, lastLogIndex: 5 }`
  3. `{ term: 2, candidateId: 12, lastLogTerm: 3, lastLogIndex: 9 }`
  4. `{ term: 2, candidateId: 11, lastLogTerm: 2, lastLogIndex: 5 }`
  5. `{ term: 3, candidateId: 12, lastLogTerm: 2, lastLogIndex: 4 }`
  6. `{ term: 3, candidateId: 13, lastLogTerm: 3, lastLogIndex: 1 }`
  7. `{ term: 3, candidateId: 11, lastLogTerm: 3, lastLogIndex: 2 }`
- **Then**:
  - Request 1 is denied with `"staleTerm"`.
  - Request 2 is granted to candidate `11`.
  - Request 3 is denied with `"alreadyVoted"`.
  - Request 4 is granted to candidate `11` (idempotent retry in term `2`).
  - Request 5 steps down to term `3`, clears `votedFor` to `null`, and denies candidate `12` with `"staleLog"`.
  - Request 6 is granted to candidate `13` in term `3`.
  - Request 7 is denied with `"alreadyVoted"` in term `3`.
  - `grantedCount = 3`, `deniedCount = 4`, and `finalState = { currentTerm: 3, votedFor: 13, lastLogTerm: 2, lastLogIndex: 5 }`.

### Scenario 2: Higher term with lower index wins over lower term with higher index

- **Given** `initialState = { currentTerm: 4, votedFor: 9, lastLogTerm: 3, lastLogIndex: 100 }`
- **When** evaluating `{ term: 5, candidateId: 1, lastLogTerm: 4, lastLogIndex: 0 }`
- **Then** the vote is granted because `lastLogTerm` `4 > 3`, yielding `finalState.currentTerm = 5` and `finalState.votedFor = 1`.
