# Spec 08: SemVer 2.0.0 Comparator and Caret Matcher

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

Package resolvers compare semantic version triples and compute major or minor or patch releases. They also test whether candidate versions match caret constraints such as `^1.2.3`, `^0.2.3`, or `^0.0.3`. Every language implementation must produce identical comparisons, bumps, and caret match flags across the full safe-integer range.

## Wire Contract

All numeric fields are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Object keys use `camelCase`:

- `Version`: `{ "major": uint, "minor": uint, "patch": uint }`
- `VersionOrder`: `"lt" | "eq" | "gt"`
- `BumpKind`: `"major" | "minor" | "patch"`
- `SpecInput`: `{ "left": Version, "right": Version, "caretBase": Version, "bumpKind": BumpKind }`
- `SpecOutput`: `{ "comparison": VersionOrder, "bumpedLeft": Version, "leftMatchesCaret": bool, "rightMatchesCaret": bool, "bumpedMatchesCaret": bool }`

## Rules

- **Rule 1 (Total lexicographic comparison):** `compareVersions(a, b)` compares `major`, then `minor`, then `patch` numerically. It returns `"lt"`, `"eq"`, or `"gt"`.
- **Rule 2 (Bounded bump semantics):** `bumpVersion(v, kind)` increments the target field capped at `9007199254740991`. A `"major"` bump zeroes `minor` and `patch`. A `"minor"` bump preserves `major` and zeroes `patch`. A `"patch"` bump preserves `major` and `minor`.
- **Rule 3 (Caret lower bound):** A candidate version `v` can match `^base` only when `compareVersions(v, base) != "lt"` (`v >= base`).
- **Rule 4 (Caret upper bound when major is positive):** When `base.major > 0`, `^base` requires `v < (base.major + 1).0.0`. That holds when `v.major == base.major` and either `v.minor > base.minor` or `(v.minor == base.minor && v.patch >= base.patch)`.
- **Rule 5 (Caret upper bound when major is zero):** When `base.major == 0` and `base.minor > 0`, `^base` matches versions where `v.major == 0` with `v.minor == base.minor` and `v.patch >= base.patch`. When both `base.major == 0` and `base.minor == 0`, `^base` matches `v == base` exclusively.
- **Rule 6 (Evaluation output and strict wire bounds):** `evaluate(input)` computes `comparison`, `bumpedLeft`, and caret match flags for `left` and `right` and `bumpedLeft`. Wire decoding rejects missing or extra keys, floats or exponents, negative tokens or `-0`, and integers above `9007199254740991`.

## Acceptance Scenarios

### Scenario 1: Positive major caret and breaking major bump

- **Given** `left = 1.2.3`, `right = 1.5.0`, `caretBase = 1.2.0`, `bumpKind = "major"`.
- **When** evaluating `SpecInput`.
- **Then** `comparison = "lt"`, `bumpedLeft = 2.0.0`, `leftMatchesCaret = true`, `rightMatchesCaret = true`, and `bumpedMatchesCaret = false`.

### Scenario 2: Zero-major minor caret and breaking minor bump

- **Given** `left = 0.2.5`, `right = 0.2.3`, `caretBase = 0.2.0`, `bumpKind = "minor"`.
- **When** evaluating `SpecInput`.
- **Then** `comparison = "gt"`, `bumpedLeft = 0.3.0`, `leftMatchesCaret = true`, `rightMatchesCaret = true`, and `bumpedMatchesCaret = false`.

### Scenario 3: Zero-major zero-minor exact patch caret

- **Given** `left = 0.0.3`, `right = 0.0.3`, `caretBase = 0.0.3`, `bumpKind = "patch"`.
- **When** evaluating `SpecInput`.
- **Then** `comparison = "eq"`, `bumpedLeft = 0.0.4`, `leftMatchesCaret = true`, `rightMatchesCaret = true`, and `bumpedMatchesCaret = false`.

### Scenario 4: Safe-integer saturation under major bump

- **Given** `left = 9007199254740991.4.7`, `right = 9007199254740991.4.8`, `caretBase = 9007199254740991.0.0`, `bumpKind = "major"`.
- **When** evaluating `SpecInput`.
- **Then** `comparison = "lt"`, `bumpedLeft = 9007199254740991.0.0`, `leftMatchesCaret = true`, `rightMatchesCaret = true`, and `bumpedMatchesCaret = true`.
