//! Atomic double-entry ledger matching `specs/35-double-entry-ledger.md` and `Specs.DoubleEntryLedger`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical specification slug.
pub const SPEC_SLUG: &str = "double-entry-ledger";

/// Outcome status for an individual ledger transfer attempt.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum TransferStatus {
    /// Transfer debited `from_idx` and credited `to_idx` atomically.
    Applied,
    /// Either `from_idx` or `to_idx` fell outside `0 .. account_count`.
    OutOfBounds,
    /// Transfer targeted the same account for source and destination.
    SelfTransfer,
    /// Source account balance was smaller than `amount`.
    InsufficientBalance,
    /// Destination account balance plus `amount` exceeded [`MAX_SAFE_INT`].
    BalanceOverflow,
}

/// Single double-entry transfer instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Transfer {
    /// Source account index.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub from_idx: u64,
    /// Destination account index.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub to_idx: u64,
    /// Unsigned amount to move from `from_idx` to `to_idx`.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub amount: u64,
}

/// Post-step trace record for a single transfer.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TransferStep {
    /// Source account index from the input transfer.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub from_idx: u64,
    /// Destination account index from the input transfer.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub to_idx: u64,
    /// Requested transfer amount.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub amount: u64,
    /// Specific validation or execution status.
    pub status: TransferStatus,
    /// Whether the transfer mutated account balances.
    pub applied: bool,
    /// Full post-step account balance vector.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub balances: Vec<u64>,
}

/// Top-level input for the double-entry ledger specification.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Initial per-account balances.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub initial_balances: Vec<u64>,
    /// Ordered sequence of transfers to execute atomically.
    pub transfers: Vec<Transfer>,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Number of accounts (`initial_balances.len()`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub account_count: u64,
    /// Final per-account balances after all transfers.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub final_balances: Vec<u64>,
    /// Initial ledger sum clamped to [`MAX_SAFE_INT`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub initial_total: u64,
    /// Final ledger sum clamped to [`MAX_SAFE_INT`].
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub final_total: u64,
    /// Per-transfer trace records in input order.
    pub steps: Vec<TransferStep>,
    /// Count of applied transfers.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    /// Count of rejected transfers.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub rejected_count: u64,
}

fn check_safe_u64(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

fn validate_input(input: &SpecInput) -> Result<(), WireError> {
    let account_count = u64::try_from(input.initial_balances.len())
        .map_err(|_| WireError::Range(String::from("initialBalances length exceeds u64")))?;
    check_safe_u64("accountCount", account_count)?;
    let tx_len = u64::try_from(input.transfers.len())
        .map_err(|_| WireError::Range(String::from("transfers length exceeds u64")))?;
    check_safe_u64("transfers.length", tx_len)?;
    for (idx, &bal) in input.initial_balances.iter().enumerate() {
        check_safe_u64(&format!("initialBalances[{idx}]"), bal)?;
    }
    for (idx, tx) in input.transfers.iter().enumerate() {
        check_safe_u64(&format!("transfers[{idx}].fromIdx"), tx.from_idx)?;
        check_safe_u64(&format!("transfers[{idx}].toIdx"), tx.to_idx)?;
        check_safe_u64(&format!("transfers[{idx}].amount"), tx.amount)?;
    }
    Ok(())
}

/// Computes the sum of `balances` in `u128`, clamped to [`MAX_SAFE_INT`].
#[must_use]
pub fn clamped_total(balances: &[u64]) -> u64 {
    let cap = u128::from(MAX_SAFE_INT);
    let mut sum = 0_u128;
    for &bal in balances {
        sum = sum.saturating_add(u128::from(bal));
        if sum >= cap {
            return MAX_SAFE_INT;
        }
    }
    u64::try_from(sum).unwrap_or(MAX_SAFE_INT)
}

/// Applies one [`Transfer`] atomically to `balances`, returning the step trace record.
#[must_use]
pub fn step_transfer(balances: &mut [u64], tx: Transfer) -> TransferStep {
    let from_opt = usize::try_from(tx.from_idx)
        .ok()
        .filter(|&i| i < balances.len());
    let to_opt = usize::try_from(tx.to_idx)
        .ok()
        .filter(|&i| i < balances.len());

    let status = match (from_opt, to_opt) {
        (None, _) | (_, None) => TransferStatus::OutOfBounds,
        (Some(from_i), Some(to_i)) if from_i == to_i => TransferStatus::SelfTransfer,
        (Some(from_i), Some(to_i)) => {
            if balances[from_i] < tx.amount {
                TransferStatus::InsufficientBalance
            } else {
                let credited = u128::from(balances[to_i]) + u128::from(tx.amount);
                if credited > u128::from(MAX_SAFE_INT) {
                    TransferStatus::BalanceOverflow
                } else {
                    balances[from_i] -= tx.amount;
                    balances[to_i] = u64::try_from(credited).unwrap_or(MAX_SAFE_INT);
                    TransferStatus::Applied
                }
            }
        }
    };

    TransferStep {
        from_idx: tx.from_idx,
        to_idx: tx.to_idx,
        amount: tx.amount,
        status,
        applied: status == TransferStatus::Applied,
        balances: balances.to_vec(),
    }
}

/// Evaluates a [`SpecInput`] transfer sequence after validating safe-integer bounds.
///
/// # Errors
///
/// Returns an error message if any balance, index, or transfer amount exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let account_count = u64::try_from(input.initial_balances.len())
        .map_err(|_| WireError::Range(String::from("accountCount exceeds u64")))?;
    let initial_total = clamped_total(&input.initial_balances);
    let mut balances = input.initial_balances.clone();
    let mut steps = Vec::with_capacity(input.transfers.len());
    let mut applied_count = 0_u64;
    let mut rejected_count = 0_u64;

    for &tx in &input.transfers {
        let rec = step_transfer(&mut balances, tx);
        if rec.applied {
            applied_count += 1;
        } else {
            rejected_count += 1;
        }
        steps.push(rec);
    }

    let final_total = clamped_total(&balances);
    Ok(SpecOutput {
        account_count,
        final_balances: balances,
        initial_total,
        final_total,
        steps,
        applied_count,
        rejected_count,
    })
}

/// Validates strict unsigned JSON tokens, parses [`SpecInput`], and evaluates it to JSON.
///
/// # Errors
///
/// Returns an error message on non-canonical numeric tokens, unknown or missing keys, type
/// mismatches, or integers exceeding [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
