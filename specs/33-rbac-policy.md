# Spec 33: IAM-Style RBAC Policy Evaluator

**Status:** Implemented
**Module:** `formal/Specs/RbacPolicy.lean`, `src/specs/rbac_policy.rs`, `ts/specs/rbacPolicy.ts`, `py/bluffproof_specs/specs/rbac_policy.py`.

## Context

IAM policy evaluators match an `(action, resource)` query against unordered `allow` and `deny` glob rules using `*` wildcards. An explicit deny overrides any number of allows, and queries matching no rules deny by default so rule ordering never alters access decisions.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `Effect`: `"allow" | "deny"`
- `PolicyRule`: `{ "effect": Effect, "action": string, "resource": string }`
- `AccessQuery`: `{ "action": string, "resource": string }`
- `SpecInput`: `{ "rules": PolicyRule[], "query": AccessQuery }`
- `DecisionReason`: `"explicitAllow" | "explicitDeny" | "defaultDeny"`
- `SpecOutput`: `{ "decision": Effect, "allowed": bool, "reason": DecisionReason, "matchedAllowCount": uint, "matchedDenyCount": uint, "matchedRuleIndices": uint[] }`

## Rules

- **Rule 1 (Wildcard match):** Pattern `*` matches zero or more Unicode scalar characters. Other characters match literally. `"*"` matches every string including `""`.
- **Rule 2 (Rule match):** A `PolicyRule` matches `query` iff `matchWildcard(rule.action, query.action)` and `matchWildcard(rule.resource, query.resource)` both hold.
- **Rule 3 (Match recording):** `matchedRuleIndices` collects zero-based indices of all matching rules in input order, with `matchedAllowCount + matchedDenyCount == matchedRuleIndices.length`.
- **Rule 4 (Precedence):** If `matchedDenyCount > 0`, return `decision = "deny"`, `allowed = false`, and `reason = "explicitDeny"`. Else if `matchedAllowCount > 0`, return `decision = "allow"`, `allowed = true`, and `reason = "explicitAllow"`. Otherwise return `decision = "deny"`, `allowed = false`, and `reason = "defaultDeny"`.
- **Rule 5 (Order invariance):** Reordering `rules` leaves `decision`, `allowed`, `reason`, and match counts unchanged.

## Acceptance tests

### Scenario: Explicit deny overrides matching allow rules

```text
Given rules:
      0. { effect: "allow", action: "s3:*", resource: "arn:aws:s3:::bucket/*" }
      1. { effect: "deny", action: "s3:DeleteObject", resource: "arn:aws:s3:::bucket/*" }
      2. { effect: "allow", action: "*", resource: "*" }
When  evaluating { action: "s3:DeleteObject", resource: "arn:aws:s3:::bucket/secret.txt" }
Then  matchedAllowCount = 2, matchedDenyCount = 1, matchedRuleIndices = [0, 1, 2]
And   decision = "deny", allowed = false, reason = "explicitDeny"
```

### Scenario: Explicit allow when deny pattern misses

```text
Given rules:
      0. { effect: "deny", action: "s3:Put*", resource: "arn:aws:s3:::bucket/*" }
      1. { effect: "allow", action: "s3:Get*", resource: "arn:aws:s3:::bucket/logs/*.json" }
When  evaluating { action: "s3:GetObject", resource: "arn:aws:s3:::bucket/logs/app.json" }
Then  matchedRuleIndices = [1], matchedAllowCount = 1, matchedDenyCount = 0
And   decision = "allow", allowed = true, reason = "explicitAllow"
```

### Scenario: Unmatched query and empty rule list default to deny

```text
Given rules = [{ effect: "allow", action: "ec2:*", resource: "prod/*" }, { effect: "allow", action: "s3:GetObject", resource: "dev/*" }]
When  evaluating { action: "ec2:StartInstances", resource: "staging/vm-1" } (and separately rules = [])
Then  both yield matchedAllowCount = 0, matchedDenyCount = 0, matchedRuleIndices = []
And   decision = "deny", allowed = false, reason = "defaultDeny"
```
