# Spec 16: Two-Phase Commit Coordinator

**Status:** Implemented
**Module:** `formal/Specs/TwoPhaseCommit.lean`, `src/specs/two_phase_commit.rs`, `ts/specs/twoPhaseCommit.ts`, `py/bluffproof_specs/specs/two_phase_commit.py`.

## Context

A two-phase commit coordinator drives `participantCount` participants from `init` through `preparing` to terminal `committed` or `aborted`. Terminal phases absorb all later messages so timeouts arriving after commit or stray yes-votes arriving after abort cannot flip an already settled outcome.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `Phase`: `"init" | "preparing" | "committed" | "aborted"`
- `EventKind`: `"startPrepare" | "voteYes" | "voteNo" | "timeout"`
- `Event`: `{ "kind": EventKind, "participantId": uint }`
- `CoordinatorState`: `{ "phase": Phase, "yesVoters": uint[], "noVoters": uint[], "timedOut": bool }`
- `EventDecision`: `{ "kind": EventKind, "participantId": uint, "applied": bool, "phaseAfter": Phase, "yesCount": uint }`
- `SpecInput`: `{ "participantCount": uint, "events": Event[] }`
- `SpecOutput`: `{ "finalState": CoordinatorState, "decisions": EventDecision[], "appliedCount": uint, "ignoredCount": uint }`

## Rules

- **Rule 1 (Initial state):** Start at `{ phase: "init", yesVoters: [], noVoters: [], timedOut: false }`.
- **Rule 2 (Init transitions):** In `"init"`, `startPrepare` moves to `"preparing"` with `applied = true`. Other events leave state fixed with `applied = false`.
- **Rule 3 (Absorbing terminals):** Once in `"committed"` or `"aborted"`, all events leave state fixed and emit `applied = false`.
- **Rule 4 (Timeout in prepare):** In `"preparing"`, `timeout` sets `phase = "aborted"`, `timedOut = true`, and `applied = true`. Repeated `startPrepare` emits `applied = false`.
- **Rule 5 (Vote no):** In `"preparing"`, `voteNo` with `participantId < participantCount` sets `phase = "aborted"`, appends `participantId` to `noVoters` if absent, and emits `applied = true`. Out-of-range IDs emit `applied = false`.
- **Rule 6 (Vote yes and commit):** In `"preparing"`, `voteYes` with valid `participantId` not in `yesVoters` appends it and sets `applied = true`. Reaching `yesVoters.length == participantCount` transitions to `"committed"`. Duplicates or out-of-range IDs emit `applied = false`.
- **Rule 7 (Commit invariants):** `"committed"` implies `participantCount > 0`, `yesVoters` holds `participantCount` distinct IDs below `participantCount`, `noVoters == []`, and `timedOut == false`. Also `decisions.length == events.length` and `appliedCount + ignoredCount == events.length`.

## Acceptance tests

### Scenario: Duplicate yes votes do not commit early, and commit absorbs timeout

```text
Given participantCount = 2
When  evaluating [startPrepare, voteYes(0), voteYes(0), voteYes(1), timeout]
Then  startPrepare enters "preparing"
And   first voteYes(0) applies with yesCount = 1
And   duplicate voteYes(0) is ignored with yesCount = 1
And   voteYes(1) transitions to "committed" with yesCount = 2
And   trailing timeout is ignored leaving phase = "committed" and timedOut = false
```

### Scenario: Vote no aborts and absorbs trailing yes votes

```text
Given participantCount = 3
When  evaluating [startPrepare, voteYes(0), voteNo(2), voteYes(1)]
Then  voteNo(2) moves to "aborted" with noVoters = [2]
And   trailing voteYes(1) is ignored leaving phase = "aborted"
```
