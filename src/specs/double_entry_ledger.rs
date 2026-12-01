//! Atomic double-entry ledger matching `specs/35-double-entry-ledger.md` and `Specs.DoubleEntryLedger`.

use serde::{Deserialize, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

pub const SPEC_SLUG: &str = "double-entry-ledger";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum TransferStatus {
    Applied,
    OutOfBounds,
    SelfTransfer,
    InsufficientBalance,
    BalanceOverflow,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Transfer {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub from_idx: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub to_idx: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub amount: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TransferStep {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub from_idx: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub to_idx: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub amount: u64,
    pub status: TransferStatus,
    pub applied: bool,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub balances: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub initial_balances: Vec<u64>,
    pub transfers: Vec<Transfer>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub account_count: u64,
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub final_balances: Vec<u64>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub initial_total: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub final_total: u64,
    pub steps: Vec<TransferStep>,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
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

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
