# Spec: SemverCaret

**Status:** Verified
**Module:** `formal/Specs/SemverCaret.lean`.

## Context

Cargo caret requirements (`^M.m.p`) allow upgrades that stay within the leftmost non-zero version component. `Specs.SemverCaret` models caret matching and lexicographic ordering for `major`, `minor`, and `patch` triples in Lean 4 so `tests/oracle_parity.rs` can compare the `semver` crate against a proved reference model.

## Wire contract

All integer components lie in `0 .. 9007199254740991` (`maxSafeInt` in `formal/Specs/OracleWire.lean`, `MAX_SAFE_INT` in `src/lib.rs`). `formal/Main.lean` rejects negative integers, `-0`, decimal points, scientific notation, and unpaired UTF-16 surrogates via `validateRawNumberTokens`, and `evalWireJson` enforces exact object keys and safe bounds on all six fields.

- Envelope: `{"spec": "semver-caret", "input": SpecInput}` (alias `"01-semver-caret"`).
- `Version`: `{"major": uint, "minor": uint, "patch": uint}`.
- `SpecInput`: `{"requirement": Version, "candidate": Version}`.
- `VersionOrder`: `"lt"`, `"eq"`, or `"gt"`.
- `SpecOutput`: `{"compatible": bool, "ordering": VersionOrder}`.

## Rules

- **Rule 1 (Positive major):** When `requirement.major > 0`, `matchesCaret` accepts `candidate` if `candidate.major = requirement.major` and `(candidate.minor, candidate.patch)` is at least `(requirement.minor, requirement.patch)`.
- **Rule 2 (Zero major, positive minor):** When `requirement.major = 0` and `requirement.minor > 0`, `matchesCaret` accepts `candidate` if `candidate.major = 0`, `candidate.minor = requirement.minor`, and `candidate.patch >= requirement.patch`.
- **Rule 3 (Zero major, zero minor):** When `requirement.major = 0` and `requirement.minor = 0`, `matchesCaret` accepts `candidate` only when `candidate` equals `requirement`.
- **Rule 4 (Reflexivity):** Every version triple matches its own caret requirement.
- **Rule 5 (Ordering):** `evaluate` computes `ordering` with `compareVersions` by comparing `requirement` against `candidate`, returning `lt` when `requirement` precedes `candidate`, `eq` when equal, and `gt` when `requirement` follows `candidate`.

## Proofs

| Item | Kind | What it proves |
|---|---|---|
| `caret_reflexive` | Theorem | `matchesCaret v v = true` holds for all `Version` values. |
| `caret_pins_major` | Theorem | Any matching candidate has `candidate.major = req.major`. |
| `caret_zero_major_pins_minor` | Theorem | When `req.major = 0`, any match pins `candidate.major = 0`, `candidate.minor = req.minor`, and `candidate.patch >= req.patch`. |
| `caret_zero_zero_exact` | Theorem | When `req.major = 0` and `req.minor = 0`, `matchesCaret candidate req = true` holds if and only if `candidate = req`. |
| `1.2.3` vs `1.9.0` | Example | `^1.2.3` accepts `1.9.0` with `ordering = lt`. |
| `0.2.3` vs `0.3.0` | Example | `^0.2.3` rejects `0.3.0` with `ordering = lt`. |
| `0.0.3` vs `0.0.4` | Example | `^0.0.3` rejects `0.0.4` with `ordering = lt`. |

## Acceptance tests

### Scenario: Positive major upgrade

```text
Given requirement = 1.2.3 and candidate = 1.9.0
When  evaluating SpecInput
Then  compatible = true and ordering = "lt"
```

### Scenario: Zero major rejects minor bump

```text
Given requirement = 0.2.3 and candidate = 0.3.0
When  evaluating SpecInput
Then  compatible = false and ordering = "lt"
```

### Scenario: Zero major and zero minor pins patch

```text
Given requirement = 0.0.3 and candidate = 0.0.4
When  evaluating SpecInput
Then  compatible = false and ordering = "lt"
```

### Scenario: Safe integer bound violation

```text
Given any component set to 9007199254740992
When  evaluating wire JSON via evalWireJson or evaluate_caret
Then  both reject the input as exceeding MAX_SAFE_INT
```
