# Spec 16: Two-Phase Commit Coordinator

- **Status:** Draft
- **Target Languages:** Lean 4, Rust, TypeScript, Python
- **Wire Contract:** Unsigned safe integers (`0 .. 9007199254740991`) and `camelCase` JSON keys

## Context

A two-phase commit coordinator drives `participantCount` participants from `init` through `preparing` to a terminal decision of `committed` or `aborted`. All implementations must enforce monotonic phase transitions, absorbing terminal states, deduplicated vote accounting, and the all-yes commit condition.

## Wire Contract

All numeric wire values are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Keys use `camelCase`:

- `Phase`: `"init" | "preparing" | "committed" | "aborted"`
- `EventKind`: `"startPrepare" | "voteYes" | "voteNo" | "timeout"`
- `Event`: `{ "kind": EventKind, "participantId": uint }`
- `CoordinatorState`: `{ "phase": Phase, "yesVoters": uint[], "noVoters": uint[], "timedOut": bool }`
- `EventDecision`: `{ "kind": EventKind, "participantId": uint, "applied": bool, "phaseAfter": Phase, "yesCount": uint }`
- `SpecInput`: `{ "participantCount": uint, "events": Event[] }`
- `SpecOutput`: `{ "finalState": CoordinatorState, "decisions": EventDecision[], "appliedCount": uint, "ignoredCount": uint }`

## Rules

- **Rule 1:** Start in `{ phase: "init", yesVoters: [], noVoters: [], timedOut: false }`.
- **Rule 2:** In `"init"`, `startPrepare` transitions to `"preparing"` with `applied = true`. All other event kinds in `"init"` are ignored (`applied = false`, state unchanged).
- **Rule 3:** Both `"committed"` and `"aborted"` are absorbing states: every event in either state leaves `phase`, `yesVoters`, `noVoters`, and `timedOut` unchanged and emits `applied = false`.
- **Rule 4:** In `"preparing"`, `timeout` transitions to `"aborted"`, sets `timedOut = true`, and emits `applied = true`. A repeated `startPrepare` in `"preparing"` is ignored (`applied = false`).
- **Rule 5:** In `"preparing"`, `voteNo` with `participantId < participantCount` transitions to `"aborted"`, appends `participantId` to `noVoters` if absent, and emits `applied = true`. An out-of-range `participantId >= participantCount` is ignored (`applied = false`).
- **Rule 6:** In `"preparing"`, `voteYes` with `participantId < participantCount` and `participantId` not in `yesVoters` appends `participantId` to `yesVoters` and sets `applied = true`. If the updated `yesVoters.length == participantCount`, `phase` transitions to `"committed"`. Duplicate `voteYes` or out-of-range `participantId >= participantCount` is ignored (`applied = false`).
- **Rule 7:** Reaching `"committed"` requires `participantCount > 0`, `yesVoters.length == participantCount` with pairwise distinct participant IDs below `participantCount`, `noVoters == []`, and `timedOut == false`. Also `decisions.length == events.length` and `appliedCount + ignoredCount == events.length`.

## Acceptance Scenarios

### Scenario 1: Duplicate yes votes do not commit before all participants agree

- **Given** `participantCount = 2`
- **When** processing `startPrepare`, `voteYes(0)`, `voteYes(0)`, `voteYes(1)`, and `timeout`
- **Then**:
  - `startPrepare` moves to `"preparing"`.
  - First `voteYes(0)` is applied (`yesCount = 1`, `"preparing"`).
  - Second `voteYes(0)` is ignored (`applied = false`, `yesCount = 1`, `"preparing"`).
  - `voteYes(1)` commits (`yesCount = 2`, `"committed"`).
  - Trailing `timeout` is absorbed (`applied = false`, stays `"committed"` with `timedOut = false`).

### Scenario 2: Vote no and timeout abort paths

- **Given** `participantCount = 3`
- **When** processing `startPrepare`, `voteYes(0)`, `voteNo(2)`, and `voteYes(1)`
- **Then** `voteNo(2)` moves to `"aborted"` (`noVoters = [2]`), and trailing `voteYes(1)` is absorbed with `applied = false`.
