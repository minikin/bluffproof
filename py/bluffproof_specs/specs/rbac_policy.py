from __future__ import annotations

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "rbac-policy"

_VALID_EFFECTS = frozenset({"allow", "deny"})
_TOP_KEYS = frozenset({"rules", "query"})
_RULE_KEYS = frozenset({"effect", "action", "resource"})
_QUERY_KEYS = frozenset({"action", "resource"})

def _match_wildcard(pattern: str, text: str) -> bool:
    m = len(pattern)
    dp = [False] * (m + 1)
    dp[m] = True
    for i in range(m - 1, -1, -1):
        dp[i] = pattern[i] == "*" and dp[i + 1]

    for ch in reversed(text):
        nxt = [False] * (m + 1)
        for i in range(m - 1, -1, -1):
            if pattern[i] == "*":
                nxt[i] = nxt[i + 1] or dp[i]
            else:
                nxt[i] = pattern[i] == ch and dp[i + 1]
        dp = nxt
    return dp[0]

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    raw_rules = top["rules"]
    if not isinstance(raw_rules, list):
        raise ValueError("payload.rules must be a list")
    require_safe_uint("rules.length", len(raw_rules))

    rules: list[tuple[str, str, str]] = []
    for idx, raw_rule in enumerate(raw_rules):
        ctx = f"rules[{idx}]"
        rule_dict = check_dict_keys(raw_rule, _RULE_KEYS, ctx)
        effect = rule_dict["effect"]
        if not isinstance(effect, str) or effect not in _VALID_EFFECTS:
            raise ValueError(f"{ctx}.effect must be 'allow' or 'deny', got {effect!r}")
        action = rule_dict["action"]
        if not isinstance(action, str):
            raise ValueError(f"{ctx}.action must be a str")
        resource = rule_dict["resource"]
        if not isinstance(resource, str):
            raise ValueError(f"{ctx}.resource must be a str")
        rules.append((effect, action, resource))

    query_dict = check_dict_keys(top["query"], _QUERY_KEYS, "query")
    q_action = query_dict["action"]
    if not isinstance(q_action, str):
        raise ValueError("query.action must be a str")
    q_resource = query_dict["resource"]
    if not isinstance(q_resource, str):
        raise ValueError("query.resource must be a str")

    matched_allow_count = 0
    matched_deny_count = 0
    matched_rule_indices: list[int] = []

    for idx, (effect, action_pat, resource_pat) in enumerate(rules):
        if _match_wildcard(action_pat, q_action) and _match_wildcard(resource_pat, q_resource):
            matched_rule_indices.append(idx)
            if effect == "allow":
                matched_allow_count += 1
            else:
                matched_deny_count += 1

    if matched_deny_count > 0:
        decision = "deny"
        allowed = False
        reason = "explicitDeny"
    elif matched_allow_count > 0:
        decision = "allow"
        allowed = True
        reason = "explicitAllow"
    else:
        decision = "deny"
        allowed = False
        reason = "defaultDeny"

    return {
        "decision": decision,
        "allowed": allowed,
        "reason": reason,
        "matchedAllowCount": matched_allow_count,
        "matchedDenyCount": matched_deny_count,
        "matchedRuleIndices": matched_rule_indices,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
