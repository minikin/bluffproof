use super::EntropyRng;
use bluffproof_specs::specs::double_entry_ledger::{SpecInput, Transfer};

/// Returns valid boundary JSON payloads matching the Lean `decide` examples and edge cases.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"initialBalances":[100,40,10],"transfers":[{"fromIdx":0,"toIdx":1,"amount":35},{"fromIdx":1,"toIdx":1,"amount":5},{"fromIdx":2,"toIdx":0,"amount":11},{"fromIdx":0,"toIdx":3,"amount":5},{"fromIdx":1,"toIdx":2,"amount":25}]}"#,
        ),
        String::from(
            r#"{"initialBalances":[20,9007199254740985],"transfers":[{"fromIdx":0,"toIdx":1,"amount":0},{"fromIdx":0,"toIdx":1,"amount":10},{"fromIdx":0,"toIdx":1,"amount":6}]}"#,
        ),
        String::from(r#"{"initialBalances":[],"transfers":[{"fromIdx":0,"toIdx":1,"amount":5}]}"#),
        String::from(r#"{"initialBalances":[0,50,9007199254740991],"transfers":[]}"#),
    ]
}

/// Returns invalid wire JSON payloads that must be rejected.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(r#"{"initialBalances":[10],"transfers":[],"extra":1}"#),
        String::from(r#"{"initialBalances":[9007199254740992],"transfers":[]}"#),
        String::from(
            r#"{"initialBalances":[10,20],"transfers":[{"fromIdx":0,"toIdx":1,"amount":-1}]}"#,
        ),
        String::from(r#"{"initialBalances":[1.5],"transfers":[]}"#),
        String::from(
            r#"{"initialBalances":[10,20],"transfers":[{"fromIdx":1e1,"toIdx":1,"amount":5}]}"#,
        ),
        String::from(
            r#"{"initialBalances":[10,20],"transfers":[{"fromIdx":-0,"toIdx":1,"amount":5}]}"#,
        ),
    ]
}

/// Deterministically maps arbitrary entropy words to a valid [`SpecInput`] JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_entropy(entropy);
    let account_count = rng.next_bounded(6);
    let mut initial_balances = Vec::with_capacity(account_count);
    for _ in 0..account_count {
        initial_balances.push(rng.next_safe_uint());
    }

    let tx_count = rng.next_bounded(16);
    let mut transfers = Vec::with_capacity(tx_count);
    let n_u64 = u64::try_from(account_count).unwrap_or(0);
    for _ in 0..tx_count {
        let from_idx = if account_count > 0 && rng.next_bounded(6) != 0 {
            u64::try_from(rng.next_bounded(account_count)).unwrap_or(0)
        } else {
            n_u64.saturating_add(u64::try_from(rng.next_bounded(3)).unwrap_or(0))
        };
        let to_idx = if account_count > 0 && rng.next_bounded(6) != 0 {
            u64::try_from(rng.next_bounded(account_count)).unwrap_or(0)
        } else {
            n_u64.saturating_add(u64::try_from(rng.next_bounded(3)).unwrap_or(0))
        };
        let amount = rng.next_safe_uint();
        transfers.push(Transfer {
            from_idx,
            to_idx,
            amount,
        });
    }

    let input = SpecInput {
        initial_balances,
        transfers,
    };
    serde_json::to_string(&input)
        .unwrap_or_else(|_| String::from(r#"{"initialBalances":[],"transfers":[]}"#))
}
