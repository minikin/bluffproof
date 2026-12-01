import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "rbac-policy";

export type Effect = "allow" | "deny";
export type DecisionReason = "explicitAllow" | "explicitDeny" | "defaultDeny";

export interface PolicyRule {
  effect: Effect;
  action: string;
  resource: string;
}

export interface AccessQuery {
  action: string;
  resource: string;
}

export interface SpecInput {
  rules: PolicyRule[];
  query: AccessQuery;
}

export interface SpecOutput {
  decision: Effect;
  allowed: boolean;
  reason: DecisionReason;
  matchedAllowCount: number;
  matchedDenyCount: number;
  matchedRuleIndices: number[];
}

const VALID_EFFECTS = new Set<string>(["allow", "deny"]);
const TOP_KEYS = ["rules", "query"] as const;
const RULE_KEYS = ["effect", "action", "resource"] as const;
const QUERY_KEYS = ["action", "resource"] as const;

function validateInput(input: unknown): asserts input is SpecInput {
  assertExactKeys("payload", input, TOP_KEYS);
  if (!Array.isArray(input.rules)) {
    throw new RangeError("payload.rules must be an array");
  }
  assertSafeUint("rules.length", input.rules.length);
  for (let i = 0; i < input.rules.length; i += 1) {
    const ctx = `rules[${i}]`;
    const rule = input.rules[i];
    assertExactKeys(ctx, rule, RULE_KEYS);
    if (typeof rule.effect !== "string" || !VALID_EFFECTS.has(rule.effect)) {
      throw new RangeError(`${ctx}.effect must be 'allow' or 'deny'`);
    }
    if (typeof rule.action !== "string") {
      throw new RangeError(`${ctx}.action must be a string`);
    }
    if (typeof rule.resource !== "string") {
      throw new RangeError(`${ctx}.resource must be a string`);
    }
  }
  assertExactKeys("query", input.query, QUERY_KEYS);
  if (typeof input.query.action !== "string") {
    throw new RangeError("query.action must be a string");
  }
  if (typeof input.query.resource !== "string") {
    throw new RangeError("query.resource must be a string");
  }
}

function matchWildcard(pattern: string, text: string): boolean {
  const pat = Array.from(pattern);
  const txt = Array.from(text);
  const m = pat.length;
  let dp = new Array<boolean>(m + 1).fill(false);
  dp[m] = true;
  for (let i = m - 1; i >= 0; i -= 1) {
    dp[i] = pat[i] === "*" && dp[i + 1];
  }
  let next = new Array<boolean>(m + 1).fill(false);
  for (let k = txt.length - 1; k >= 0; k -= 1) {
    const ch = txt[k];
    next[m] = false;
    for (let i = m - 1; i >= 0; i -= 1) {
      if (pat[i] === "*") {
        next[i] = next[i + 1] || dp[i];
      } else {
        next[i] = pat[i] === ch && dp[i + 1];
      }
    }
    const tmp = dp;
    dp = next;
    next = tmp;
  }
  return dp[0];
}

function ruleMatches(query: AccessQuery, rule: PolicyRule): boolean {
  return (
    matchWildcard(rule.action, query.action) &&
    matchWildcard(rule.resource, query.resource)
  );
}

export function evaluate(input: SpecInput): SpecOutput {
  validateInput(input);
  let matchedAllowCount = 0;
  let matchedDenyCount = 0;
  const matchedRuleIndices: number[] = [];

  for (let idx = 0; idx < input.rules.length; idx += 1) {
    const rule = input.rules[idx];
    if (ruleMatches(input.query, rule)) {
      matchedRuleIndices.push(idx);
      if (rule.effect === "allow") {
        matchedAllowCount += 1;
      } else {
        matchedDenyCount += 1;
      }
    }
  }

  if (matchedDenyCount > 0) {
    return {
      decision: "deny",
      allowed: false,
      reason: "explicitDeny",
      matchedAllowCount,
      matchedDenyCount,
      matchedRuleIndices,
    };
  }
  if (matchedAllowCount > 0) {
    return {
      decision: "allow",
      allowed: true,
      reason: "explicitAllow",
      matchedAllowCount,
      matchedDenyCount,
      matchedRuleIndices,
    };
  }
  return {
    decision: "deny",
    allowed: false,
    reason: "defaultDeny",
    matchedAllowCount,
    matchedDenyCount,
    matchedRuleIndices,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
