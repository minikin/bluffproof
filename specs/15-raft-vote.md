# Spec 15: Raft Leader Election Vote Safety

**Status:** Implemented
**Module:** `formal/Specs/RaftVote.lean`, `src/specs/raft_vote.rs`, `ts/specs/raftVote.ts`, `py/bluffproof_specs/specs/raft_vote.py`.

## Context

A Raft server handling `RequestVote` RPCs grants at most one candidate per term and rejects candidates whose logs trail the voter's own `(lastLogTerm, lastLogIndex)`. Higher-term requests step down the voter and clear `votedFor` even when the caller's log turns out to be stale.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `VoterState`: `{ "currentTerm": uint, "votedFor": uint | null, "lastLogTerm": uint, "lastLogIndex": uint }`
- `RequestVote`: `{ "term": uint, "candidateId": uint, "lastLogTerm": uint, "lastLogIndex": uint }`
- `DenialReason`: `"none" | "staleTerm" | "alreadyVoted" | "staleLog"`
- `VoteDecision`: `{ "requestTerm": uint, "candidateId": uint, "responseTerm": uint, "voteGranted": bool, "reason": DenialReason, "votedForAfter": uint | null }`
- `SpecInput`: `{ "initialState": VoterState, "requests": RequestVote[] }`
- `SpecOutput`: `{ "finalState": VoterState, "decisions": VoteDecision[], "grantedCount": uint, "deniedCount": uint }`

## Rules

- **Rule 1 (Stale term):** If `request.term < state.currentTerm`, deny with `voteGranted = false`, `reason = "staleTerm"`, and `responseTerm = state.currentTerm`, keeping `state` unchanged.
- **Rule 2 (Step-down):** If `request.term > state.currentTerm`, set `currentTerm = request.term` and reset `votedFor = null` before checking vote or log state, leaving `lastLogTerm` and `lastLogIndex` unchanged.
- **Rule 3 (Single vote per term):** After Rule 2, if `votedFor` is `id` with `id != request.candidateId`, deny with `voteGranted = false` and `reason = "alreadyVoted"` leaving `votedFor` intact.
- **Rule 4 (Log freshness):** Candidate `(request.lastLogTerm, request.lastLogIndex)` is up to date iff `request.lastLogTerm > state.lastLogTerm` or (`request.lastLogTerm == state.lastLogTerm && request.lastLogIndex >= state.lastLogIndex`). Otherwise deny with `voteGranted = false` and `reason = "staleLog"`, retaining the updated `currentTerm` and `votedFor`.
- **Rule 5 (Grant):** Otherwise set `votedFor = request.candidateId` and `voteGranted = true`. Return `reason = "none"`, `responseTerm = request.term`, and `votedForAfter = request.candidateId`.
- **Rule 6 (Safety invariants):** `currentTerm` never decreases, `lastLogTerm` and `lastLogIndex` stay fixed, any two granted decisions sharing `responseTerm` name the same `candidateId`, and `grantedCount + deniedCount == requests.length`.

## Acceptance tests

### Scenario: Same-term exclusion, idempotent retry, and step-down before stale log denial

```text
Given initialState = { currentTerm: 2, votedFor: null, lastLogTerm: 2, lastLogIndex: 5 }
When  evaluating:
      1. { term: 1, candidateId: 10, lastLogTerm: 3, lastLogIndex: 1 }
      2. { term: 2, candidateId: 11, lastLogTerm: 2, lastLogIndex: 5 }
      3. { term: 2, candidateId: 12, lastLogTerm: 3, lastLogIndex: 9 }
      4. { term: 2, candidateId: 11, lastLogTerm: 2, lastLogIndex: 5 }
      5. { term: 3, candidateId: 12, lastLogTerm: 2, lastLogIndex: 4 }
      6. { term: 3, candidateId: 13, lastLogTerm: 3, lastLogIndex: 1 }
      7. { term: 3, candidateId: 11, lastLogTerm: 3, lastLogIndex: 2 }
Then  request 1 denies as "staleTerm"
And   request 2 grants to 11, request 3 denies as "alreadyVoted", request 4 idempotently grants to 11
And   request 5 steps down to term 3, clears votedFor, and denies 12 as "staleLog"
And   request 6 grants to 13, request 7 denies as "alreadyVoted"
And   grantedCount = 3, deniedCount = 4
And   finalState = { currentTerm: 3, votedFor: 13, lastLogTerm: 2, lastLogIndex: 5 }
```

### Scenario: Higher log term beats higher log index

```text
Given initialState = { currentTerm: 4, votedFor: 9, lastLogTerm: 3, lastLogIndex: 100 }
When  evaluating { term: 5, candidateId: 1, lastLogTerm: 4, lastLogIndex: 0 }
Then  vote is granted (lastLogTerm 4 > 3)
And   finalState.currentTerm = 5, finalState.votedFor = 1
```
