use super::EntropyRng;
use bluffproof_specs::specs::rbac_policy::{AccessQuery, Effect, PolicyRule, SpecInput};

/// Returns boundary and scenario JSON inputs matching the Lean `decide` examples.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"rules":[{"effect":"allow","action":"s3:*","resource":"arn:aws:s3:::bucket/*"},{"effect":"deny","action":"s3:DeleteObject","resource":"arn:aws:s3:::bucket/*"},{"effect":"allow","action":"*","resource":"*"}],"query":{"action":"s3:DeleteObject","resource":"arn:aws:s3:::bucket/secret.txt"}}"#,
        ),
        String::from(
            r#"{"rules":[{"effect":"deny","action":"s3:Put*","resource":"arn:aws:s3:::bucket/*"},{"effect":"allow","action":"s3:Get*","resource":"arn:aws:s3:::bucket/logs/*.json"}],"query":{"action":"s3:GetObject","resource":"arn:aws:s3:::bucket/logs/app.json"}}"#,
        ),
        String::from(
            r#"{"rules":[{"effect":"allow","action":"ec2:*","resource":"prod/*"},{"effect":"allow","action":"s3:GetObject","resource":"dev/*"}],"query":{"action":"ec2:StartInstances","resource":"staging/vm-1"}}"#,
        ),
        String::from(r#"{"rules":[],"query":{"action":"iam:ListUsers","resource":"*"}}"#),
    ]
}

/// Returns invalid wire JSON payloads that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"rules":[],"query":{"action":"read","resource":"doc"},"extra":1}"#),
        String::from(
            r#"{"rules":[],"query":{"action":"read","resource":"doc"},"extra":9007199254740992}"#,
        ),
        String::from(r#"{"rules":[],"query":{"action":-1,"resource":"doc"}}"#),
        String::from(r#"{"rules":[],"query":{"action":1.5,"resource":"doc"}}"#),
        String::from(r#"{"rules":[],"query":{"action":1e1,"resource":"doc"}}"#),
        String::from(r#"{"rules":[],"query":{"action":-0,"resource":"doc"}}"#),
        String::from(
            r#"{"rules":[{"effect":"permit","action":"*","resource":"*"}],"query":{"action":"read","resource":"doc"}}"#,
        ),
    ]
}

const ACTIONS: [&str; 9] = [
    "",
    "*",
    "s3:*",
    "s3:Get*",
    "s3:GetObject",
    "s3:PutObject",
    "s3:DeleteObject",
    "ec2:RunInstances",
    "iam:*",
];

const RESOURCES: [&str; 9] = [
    "",
    "*",
    "bucket/*",
    "bucket/logs/*",
    "bucket/logs/app.json",
    "bucket/secret.txt",
    "prod/*",
    "prod/db",
    "*.json",
];

fn next_token(rng: &mut EntropyRng, pool: &[&str]) -> String {
    const CHARS: &[u8] = b"ab*/:";
    if rng.next_bounded(4) < 3 {
        let idx = rng.next_bounded(pool.len());
        return String::from(pool[idx]);
    }
    let len = rng.next_bounded(8);
    let mut out = String::with_capacity(len);
    for _ in 0..len {
        let ch = CHARS[rng.next_bounded(CHARS.len())] as char;
        out.push(ch);
    }
    out
}

/// Deterministically maps arbitrary entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_entropy(entropy);
    let rule_count = rng.next_bounded(12);
    let mut rules = Vec::with_capacity(rule_count);
    for _ in 0..rule_count {
        let effect = if rng.next_bounded(3) == 0 {
            Effect::Deny
        } else {
            Effect::Allow
        };
        rules.push(PolicyRule {
            effect,
            action: next_token(&mut rng, &ACTIONS),
            resource: next_token(&mut rng, &RESOURCES),
        });
    }
    let query = AccessQuery {
        action: next_token(&mut rng, &ACTIONS),
        resource: next_token(&mut rng, &RESOURCES),
    };
    let input = SpecInput { rules, query };
    serde_json::to_string(&input).unwrap_or_default()
}
