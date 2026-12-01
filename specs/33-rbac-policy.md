# Spec 33: IAM-Style RBAC Policy Evaluator

- **Status:** Draft
- **Target Languages:** Lean 4, Rust, TypeScript, Python
- **Wire Contract:** Unsigned safe integers (`0 .. 9007199254740991`) and `camelCase` JSON keys

## Context

Identity and access management (IAM) evaluators check an incoming action and resource pair against a policy list of `allow` and `deny` rules. Across Lean 4, Rust, TypeScript, and Python, every implementation must evaluate wildcard patterns identically and apply strict deny-override precedence: explicit deny beats allow, allow beats default deny, and unmatched queries deny by default.

## Wire Contract

All output counts and rule indices are unsigned safe integers in `0 .. 9007199254740991` (`2^53 - 1`). Keys use `camelCase`:

- `Effect`: `"allow" | "deny"`
- `PolicyRule`: `{ "effect": Effect, "action": string, "resource": string }`
- `AccessQuery`: `{ "action": string, "resource": string }`
- `SpecInput`: `{ "rules": PolicyRule[], "query": AccessQuery }`
- `DecisionReason`: `"explicitAllow" | "explicitDeny" | "defaultDeny"`
- `SpecOutput`: `{ "decision": Effect, "allowed": bool, "reason": DecisionReason, "matchedAllowCount": uint, "matchedDenyCount": uint, "matchedRuleIndices": uint[] }`

## Rules

- **Rule 1 (Wildcard matching):** A pattern string matches a target string when `*` matches zero or more Unicode scalar characters and every other character matches itself literally. Exact literal equality is a special case with zero `*` characters, and `"*"` matches every string including `""`.
- **Rule 2 (Rule matching):** A `PolicyRule` matches `query` iff `matchWildcard(rule.action, query.action)` is true and `matchWildcard(rule.resource, query.resource)` is true.
- **Rule 3 (Match trace and counts):** `matchedRuleIndices` collects the zero-based indices of all matching rules in input order. `matchedAllowCount` counts matching `"allow"` rules, and `matchedDenyCount` counts matching `"deny"` rules, with `matchedAllowCount + matchedDenyCount == matchedRuleIndices.length`.
- **Rule 4 (Explicit deny override):** If `matchedDenyCount > 0`, return `decision = "deny"` and `allowed = false` with `reason = "explicitDeny"`. Matching `"allow"` rules do not override a `"deny"`.
- **Rule 5 (Explicit allow):** If `matchedDenyCount == 0` and `matchedAllowCount > 0`, return `decision = "allow"`, `allowed = true`, and `reason = "explicitAllow"`.
- **Rule 6 (Default deny):** If no rule matches `query` (including when `rules` is empty), return `decision = "deny"`, `allowed = false`, and `reason = "defaultDeny"`.
- **Rule 7 (Order independence of verdict):** Reordering `rules` preserves `decision` and `allowed`. The `reason` and both match counts stay identical too.

## Acceptance Scenarios

### Scenario 1: Explicit deny overrides multiple allow rules

- **Given** `rules` with `allow` (`"s3:*"` on `"arn:aws:s3:::bucket/*"`), `deny` (`"s3:DeleteObject"` on `"arn:aws:s3:::bucket/*"`), and `allow` (`"*"` on `"*"`)
- **When** evaluating `query = { action: "s3:DeleteObject", resource: "arn:aws:s3:::bucket/secret.txt" }`
- **Then** all three rules match (`matchedAllowCount = 2`, `matchedDenyCount = 1`, `matchedRuleIndices = [0, 1, 2]`), and the verdict is `decision = "deny"`, `allowed = false`, `reason = "explicitDeny"`.

### Scenario 2: Explicit allow when deny does not match

- **Given** `rules` with `deny` (`"s3:Put*"` on `"arn:aws:s3:::bucket/*"`) and `allow` (`"s3:Get*"` on `"arn:aws:s3:::bucket/logs/*.json"`)
- **When** evaluating `query = { action: "s3:GetObject", resource: "arn:aws:s3:::bucket/logs/app.json" }`
- **Then** only index `1` matches (`matchedAllowCount = 1`, `matchedDenyCount = 0`), yielding `decision = "allow"`, `allowed = true`, `reason = "explicitAllow"`.

### Scenario 3: Partial mismatch and empty policy yield default deny

- **Given** `rules = [{ effect: "allow", action: "ec2:*", resource: "prod/*" }, { effect: "allow", action: "s3:GetObject", resource: "dev/*" }]` and `query = { action: "ec2:StartInstances", resource: "staging/vm-1" }`, plus an empty `rules = []` case
- **When** evaluating both inputs
- **Then** both yield `matchedAllowCount = 0`, `matchedDenyCount = 0`, `matchedRuleIndices = []`, `decision = "deny"`, `allowed = false`, and `reason = "defaultDeny"`.
