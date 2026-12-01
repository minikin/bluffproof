//! IAM-style RBAC policy evaluator matching `specs/33-rbac-policy.md` and `Specs.RbacPolicy`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "rbac-policy";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Effect {
    Allow,
    Deny,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PolicyRule {
    pub effect: Effect,
    pub action: String,
    pub resource: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AccessQuery {
    pub action: String,
    pub resource: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub rules: Vec<PolicyRule>,
    pub query: AccessQuery,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum DecisionReason {
    ExplicitAllow,
    ExplicitDeny,
    DefaultDeny,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub decision: Effect,
    pub allowed: bool,
    pub reason: DecisionReason,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub matched_allow_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub matched_deny_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub matched_rule_indices: Vec<u64>,
}

fn match_wildcard(pattern: &str, text: &str) -> bool {
    let pat: Vec<char> = pattern.chars().collect();
    let target: Vec<char> = text.chars().collect();
    let m = pat.len();
    let mut dp = vec![false; m + 1];
    dp[m] = true;
    for i in (0..m).rev() {
        dp[i] = pat[i] == '*' && dp[i + 1];
    }
    let mut next = vec![false; m + 1];
    for &ch in target.iter().rev() {
        next[m] = false;
        for i in (0..m).rev() {
            next[i] = if pat[i] == '*' {
                next[i + 1] || dp[i]
            } else {
                pat[i] == ch && dp[i + 1]
            };
        }
        dp.copy_from_slice(&next);
    }
    dp[0]
}

fn rule_matches(query: &AccessQuery, rule: &PolicyRule) -> bool {
    match_wildcard(&rule.action, &query.action) && match_wildcard(&rule.resource, &query.resource)
}

pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    let rules_len = u64::try_from(input.rules.len())
        .map_err(|_| WireError::Range(String::from("rules length exceeds u64")))?;
    if rules_len > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field 'rules.length' value {rules_len} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }

    let mut matched_allow_count = 0_u64;
    let mut matched_deny_count = 0_u64;
    let mut matched_rule_indices = Vec::new();

    for (idx, rule) in input.rules.iter().enumerate() {
        if rule_matches(&input.query, rule) {
            let idx_u64 = u64::try_from(idx)
                .map_err(|_| WireError::Range(String::from("rule index exceeds u64")))?;
            matched_rule_indices.push(idx_u64);
            match rule.effect {
                Effect::Allow => matched_allow_count += 1,
                Effect::Deny => matched_deny_count += 1,
            }
        }
    }

    let (decision, allowed, reason) = if matched_deny_count > 0 {
        (Effect::Deny, false, DecisionReason::ExplicitDeny)
    } else if matched_allow_count > 0 {
        (Effect::Allow, true, DecisionReason::ExplicitAllow)
    } else {
        (Effect::Deny, false, DecisionReason::DefaultDeny)
    };

    Ok(SpecOutput {
        decision,
        allowed,
        reason,
        matched_allow_count,
        matched_deny_count,
        matched_rule_indices,
    })
}

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
