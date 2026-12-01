# Spec: CidrAcl

**Status:** Verified
**Module:** `formal/Specs/CidrAcl.lean`.

## Context

IPv4 CIDR access-control lists evaluate an ordered sequence of prefix rules against a 32-bit packet address and return the first matching action. Two boundaries commonly diverge between implementations: unmasked host bits in a rule prefix must clear down to the network base address before range checks run, and extreme prefix lengths (`0` and `32`) must span the full IPv4 space or a single host without integer underflow or address-family misdetection.

## Wire contract

The oracle binary reads one JSON envelope per line from `stdin` (`{"spec": "cidr-acl", "input": <SpecInput>}`) and writes one JSON response per line to `stdout`.

| Type | Field | Domain and representation |
|---|---|---|
| `SpecInput` | `rules` | JSON array of `AclRule` objects in evaluation order. |
| `SpecInput` | `packetIp` | Unsigned integer in `0` to `4294967295` (`maxIpv4`). |
| `AclRule` | `addr` | Unsigned integer in `0` to `4294967295` (`maxIpv4`). |
| `AclRule` | `prefixLen` | Unsigned integer in `0` to `32`. |
| `AclRule` | `action` | String `"allow"` or `"deny"`. |
| `SpecOutput` | `decision` | String `"allow"` or `"deny"`. |
| `SpecOutput` | `matchedIndex` | Zero-based `Nat` index of the winning rule, or `null`. |
| `SpecOutput` | `normalized` | Array of `NormalizedRule` entries in input order. |
| `NormalizedRule` | `network` | Masked base address (`networkAddr`) as an unsigned integer. |
| `NormalizedRule` | `broadcast` | Upper inclusive address (`broadcastAddr`) as an unsigned integer. |
| `NormalizedRule` | `prefixLen` | Rule prefix length in `0` to `32`. |
| `NormalizedRule` | `action` | String `"allow"` or `"deny"`. |

`evalWireJson` in `formal/Specs/CidrAcl.lean` and `evaluate` in `src/cidr_acl/__init__.py` reject unknown or missing object keys, non-array `rules`, non-string `action` values (including object-encoded unit enums), booleans where integers are expected, floats or negative numbers, values exceeding `maxSafeInt` (`9007199254740991`), addresses above `maxIpv4`, and `prefixLen` values above `32`.

## Rules

- **Rule 1 (Subnet bounds):** `blockSize p` is `2 ^ (32 - p)`. `networkAddr addr p` equals `addr - addr % blockSize p`, and `broadcastAddr addr p` equals `networkAddr addr p + blockSize p - 1`.
- **Rule 2 (Rule match):** `matchesRule ip r` returns `true` when `networkAddr r.addr r.prefixLen <= ip` and `ip <= broadcastAddr r.addr r.prefixLen`.
- **Rule 3 (First-match precedence):** `firstMatch` scans `rules` starting at index `0` and returns `some (idx, r.action)` for the lowest index where `matchesRule` is `true`.
- **Rule 4 (Default deny):** When `rules` is empty or no rule matches `packetIp`, `evaluate` returns `decision = Action.deny` (`"deny"`) and `matchedIndex = none` (`null`).
- **Rule 5 (Preserved normalization):** `normalized` always has the same length and order as `rules`, recording the masked bounds of every rule even when an earlier rule short-circuits the decision.

## Formal invariants

All four theorems in `formal/Specs/CidrAcl.lean` compile with zero `sorry` placeholders, and `formal/Specs/CidrAclCheck.lean` audits their axioms via `#print axioms`.

| Theorem | Property established |
|---|---|
| `empty_acl_denies` | An empty rule list yields `Action.deny`, `matchedIndex = none`, and `normalized = []` for any `packetIp`. |
| `network_le_broadcast` | `networkAddr addr p <= broadcastAddr addr p` holds for all `addr` and `p`. |
| `prefix32_exact_match` | A `prefixLen = 32` rule matches `ip` if and only if `ip = addr`. |
| `prefix0_matches_all` | A `prefixLen = 0` rule with `addr <= maxIpv4` matches every `ip <= maxIpv4`. |

## Acceptance tests

### Scenario: First-match precedence across overlapping prefixes

```text
Given rules = [
  {"addr": 167837696, "prefixLen": 16, "action": "allow"},
  {"addr": 167772160, "prefixLen": 24, "action": "deny"},
  {"addr": 167772160, "prefixLen": 8,  "action": "allow"}
], packetIp = 167772202
When evaluating SpecInput
Then decision = "deny", matchedIndex = 1
```

### Scenario: Default deny on empty rule list

```text
Given rules = [], packetIp = 167772161
When evaluating SpecInput
Then decision = "deny", matchedIndex = null, normalized = []
```

### Scenario: Unmasked host bits normalize to the subnet base

```text
Given rules = [{"addr": 3232235876, "prefixLen": 24, "action": "allow"}], packetIp = 3232235777
When evaluating SpecInput
Then decision = "allow", matchedIndex = 0, normalized = [{"network": 3232235776, "broadcast": 3232236031, "prefixLen": 24, "action": "allow"}]
```

### Scenario: Out-of-range prefix rejection

```text
Given rules = [{"addr": 0, "prefixLen": 33, "action": "allow"}], packetIp = 0
When sending the request to evalWireJson or calling evaluate
Then the oracle returns {"error": ...} and Python raises ValueError
```
