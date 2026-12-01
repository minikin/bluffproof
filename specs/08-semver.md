# Spec 08: SemVer 2.0.0 Comparator and Caret Matcher

**Status:** Implemented
**Module:** `formal/Specs/Semver.lean`, `src/specs/semver.rs`, `ts/specs/semver.ts`, `py/bluffproof_specs/specs/semver.py`.

## Context

Dependency resolvers compare `(major, minor, patch)` triples, bump components, and check caret constraints such as `^1.2.3`, `^0.2.3`, and `^0.0.3`. Caret upper bounds branch differently when `major == 0` and when both `major == 0` and `minor == 0`, and bumping `9007199254740991` must saturate without crossing the safe-integer ceiling.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `Version`: `{ "major": uint, "minor": uint, "patch": uint }`
- `VersionOrder`: `"lt" | "eq" | "gt"`
- `BumpKind`: `"major" | "minor" | "patch"`
- `SpecInput`: `{ "left": Version, "right": Version, "caretBase": Version, "bumpKind": BumpKind }`
- `SpecOutput`: `{ "comparison": VersionOrder, "bumpedLeft": Version, "leftMatchesCaret": bool, "rightMatchesCaret": bool, "bumpedMatchesCaret": bool }`

## Rules

- **Rule 1 (Lexicographic order):** `compareVersions(a, b)` compares `major`, then `minor`, then `patch` numerically and returns `"lt"`, `"eq"`, or `"gt"`.
- **Rule 2 (Bounded bump):** `bumpVersion(v, kind)` increments the chosen field saturating at `9007199254740991`. `"major"` zeroes `minor` and `patch`, `"minor"` keeps `major` and zeroes `patch`, and `"patch"` keeps `major` and `minor`.
- **Rule 3 (Caret lower bound):** Matching `^base` requires `compareVersions(v, base) != "lt"`.
- **Rule 4 (Positive-major caret):** When `base.major > 0`, `^base` holds iff `v >= base` and `v.major == base.major`.
- **Rule 5 (Zero-major carets):** When `base.major == 0` and `base.minor > 0`, `^base` holds iff `v.major == 0`, `v.minor == base.minor`, and `v.patch >= base.patch`. When `base.major == 0` and `base.minor == 0`, `^base` matches `v == base` only.
- **Rule 6 (Evaluation):** `evaluate(input)` computes `comparison` between `left` and `right` alongside `bumpedLeft`. It also evaluates caret match flags for `left`, `right`, and `bumpedLeft`.

## Acceptance tests

### Scenario: Positive major caret and major bump

```text
Given left = 1.2.3, right = 1.5.0, caretBase = 1.2.0, bumpKind = "major"
When  evaluating SpecInput
Then  comparison = "lt", bumpedLeft = 2.0.0
And   leftMatchesCaret = true, rightMatchesCaret = true, bumpedMatchesCaret = false
```

### Scenario: Zero-major minor caret and minor bump

```text
Given left = 0.2.5, right = 0.2.3, caretBase = 0.2.0, bumpKind = "minor"
When  evaluating SpecInput
Then  comparison = "gt", bumpedLeft = 0.3.0
And   leftMatchesCaret = true, rightMatchesCaret = true, bumpedMatchesCaret = false
```

### Scenario: Exact patch match under zero major and minor

```text
Given left = 0.0.3, right = 0.0.3, caretBase = 0.0.3, bumpKind = "patch"
When  evaluating SpecInput
Then  comparison = "eq", bumpedLeft = 0.0.4
And   leftMatchesCaret = true, rightMatchesCaret = true, bumpedMatchesCaret = false
```

### Scenario: Major bump saturates at safe-integer cap

```text
Given left = 9007199254740991.4.7, right = 9007199254740991.4.8, caretBase = 9007199254740991.0.0, bumpKind = "major"
When  evaluating SpecInput
Then  comparison = "lt", bumpedLeft = 9007199254740991.0.0
And   leftMatchesCaret = true, rightMatchesCaret = true, bumpedMatchesCaret = true
```
