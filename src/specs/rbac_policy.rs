//! IAM-style RBAC policy evaluator matching `specs/33-rbac-policy.md` and `Specs.RbacPolicy`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical specification slug.
pub const SPEC_SLUG: &str = "rbac-policy";

/// Policy rule effect or final authorization decision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Effect {
    /// Permit access.
    Allow,
    /// Forbid access.
    Deny,
}

/// Single IAM-style authorization rule.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PolicyRule {
    /// Whether matching this rule proposes `Allow` or `Deny`.
    pub effect: Effect,
    /// Action pattern supporting `*` wildcards.
    pub action: String,
    /// Resource pattern supporting `*` wildcards.
    pub resource: String,
}

/// Incoming authorization query.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct AccessQuery {
    /// Concrete action requested.
    pub action: String,
    /// Concrete resource targeted.
    pub resource: String,
}

/// Top-level input for RBAC policy evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Ordered list of policy rules.
    pub rules: Vec<PolicyRule>,
    /// Query to evaluate against `rules`.
    pub query: AccessQuery,
}

/// Explanation of the final policy decision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum DecisionReason {
    /// At least one `Allow` rule matched and zero `Deny` rules matched.
    ExplicitAllow,
    /// At least one `Deny` rule matched, overriding any matching `Allow`.
    ExplicitDeny,
    /// Zero rules matched the query.
    DefaultDeny,
}

/// Evaluation outcome and matched-rule breakdown.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Final authorization effect.
    pub decision: Effect,
    /// Boolean mirror of `decision == Effect::Allow`.
    pub allowed: bool,
    /// Detailed verdict classification.
    pub reason: DecisionReason,
    /// Count of matching `Allow` rules.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub matched_allow_count: u64,
    /// Count of matching `Deny` rules.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub matched_deny_count: u64,
    /// Zero-based indices of all matching rules in input order.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub matched_rule_indices: Vec<u64>,
}

/// Matches a `*`-wildcard pattern against `text` using O(|pat| * |text|) suffix DP.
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

/// Evaluates an IAM-style [`SpecInput`] using explicit-deny override and default-deny semantics.
///
/// # Errors
///
/// Returns an explanatory message if `input.rules.len()` exceeds [`MAX_SAFE_INT`].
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

/// Validates strict unsigned JSON tokens, parses [`SpecInput`], and evaluates it to JSON.
///
/// # Errors
///
/// Returns an explanatory message on non-canonical numbers, unknown or missing keys, or type
/// mismatches.
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
