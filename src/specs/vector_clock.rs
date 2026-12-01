//! Vector clock specification matching `specs/14-vector-clock.md` and `Specs.VectorClock`.

use serde::{Deserialize, Deserializer, Serialize};

use crate::wire::{
    MAX_SAFE_INT, WireError, deserialize_safe_u64, deserialize_safe_u64_vec, from_json_strict,
};

/// Canonical specification slug.
pub const SPEC_SLUG: &str = "vector-clock";

/// Vector clock operation kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum OpKind {
    /// Increment a node's own logical counter.
    Tick,
    /// Pointwise maximum merge from `node_b` into `node_a`.
    Merge,
    /// Partial causal comparison of `node_a` against `node_b`.
    Compare,
}

/// Partial causal ordering outcome between two vector clocks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum CausalOrder {
    /// Left clock strictly precedes right clock.
    Before,
    /// Left clock strictly follows right clock.
    After,
    /// Both clocks are entrywise equal.
    Equal,
    /// Neither clock dominates the other.
    Concurrent,
}

/// Single vector clock operation in a trace.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Operation {
    /// Operation variant to execute.
    pub kind: OpKind,
    /// Primary target node index.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_a: u64,
    /// Secondary peer node index (ignored for `OpKind::Tick`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_b: u64,
}

fn deserialize_safe_u64_matrix<'de, D>(deserializer: D) -> Result<Vec<Vec<u64>>, D::Error>
where
    D: Deserializer<'de>,
{
    let rows = Vec::<Vec<u64>>::deserialize(deserializer)?;
    for row in &rows {
        for &val in row {
            if val > MAX_SAFE_INT {
                return Err(serde::de::Error::custom(format!(
                    "integer value {val} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
                )));
            }
        }
    }
    Ok(rows)
}

/// Top-level vector clock specification input.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Initial per-node clock rows, normalized to `initial_clocks.len()`.
    #[serde(deserialize_with = "deserialize_safe_u64_matrix")]
    pub initial_clocks: Vec<Vec<u64>>,
    /// Ordered sequence of operations to apply.
    pub operations: Vec<Operation>,
}

/// Per-operation trace record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct StepResult {
    /// Executed operation kind.
    pub kind: OpKind,
    /// Primary node index from input.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_a: u64,
    /// Secondary node index from input.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_b: u64,
    /// Whether the node indices were in range and the operation ran.
    pub applied: bool,
    /// Causal ordering when `kind == OpKind::Compare` and `applied == true`.
    pub order: Option<CausalOrder>,
    /// Resulting or inspected clock at `node_a`, or empty when `applied == false`.
    #[serde(deserialize_with = "deserialize_safe_u64_vec")]
    pub clock: Vec<u64>,
}

/// Aggregated output for a vector clock trace.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Number of nodes (`initial_clocks.len()`).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub node_count: u64,
    /// Final normalized clocks for all nodes.
    #[serde(deserialize_with = "deserialize_safe_u64_matrix")]
    pub final_clocks: Vec<Vec<u64>>,
    /// Step-by-step trace aligned with input `operations`.
    pub steps: Vec<StepResult>,
    /// Count of applied operations.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub applied_count: u64,
    /// Count of `CausalOrder::Before` comparisons.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub before_count: u64,
    /// Count of `CausalOrder::After` comparisons.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub after_count: u64,
    /// Count of `CausalOrder::Equal` comparisons.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub equal_count: u64,
    /// Count of `CausalOrder::Concurrent` comparisons.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub concurrent_count: u64,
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
    let node_count = u64::try_from(input.initial_clocks.len())
        .map_err(|_| WireError::Range(String::from("initialClocks length exceeds u64")))?;
    check_safe_u64("nodeCount", node_count)?;
    let op_len = u64::try_from(input.operations.len())
        .map_err(|_| WireError::Range(String::from("operations length exceeds u64")))?;
    check_safe_u64("operations.length", op_len)?;
    for (r_idx, row) in input.initial_clocks.iter().enumerate() {
        for (c_idx, &val) in row.iter().enumerate() {
            check_safe_u64(&format!("initialClocks[{r_idx}][{c_idx}]"), val)?;
        }
    }
    for (idx, op) in input.operations.iter().enumerate() {
        check_safe_u64(&format!("operations[{idx}].nodeA"), op.node_a)?;
        check_safe_u64(&format!("operations[{idx}].nodeB"), op.node_b)?;
    }
    Ok(())
}

fn normalize_clock(n: usize, row: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(row.get(i).copied().unwrap_or(0));
    }
    out
}

fn safe_succ(v: u64) -> u64 {
    if v < MAX_SAFE_INT { v + 1 } else { v }
}

fn merge_clocks(a: &[u64], b: &[u64]) -> Vec<u64> {
    let min_len = a.len().min(b.len());
    let mut out = Vec::with_capacity(a.len().max(b.len()));
    for i in 0..min_len {
        out.push(a[i].max(b[i]));
    }
    if a.len() > min_len {
        out.extend_from_slice(&a[min_len..]);
    } else if b.len() > min_len {
        out.extend_from_slice(&b[min_len..]);
    }
    out
}

fn le_clock(a: &[u64], b: &[u64]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(&x, &y)| x <= y)
}

fn compare_clocks(a: &[u64], b: &[u64]) -> CausalOrder {
    let a_le_b = le_clock(a, b);
    let b_le_a = le_clock(b, a);
    match (a_le_b, b_le_a) {
        (true, true) => CausalOrder::Equal,
        (true, false) => CausalOrder::Before,
        (false, true) => CausalOrder::After,
        (false, false) => CausalOrder::Concurrent,
    }
}

fn step_clock(clocks: &mut [Vec<u64>], op: Operation) -> StepResult {
    let idx_a = usize::try_from(op.node_a)
        .ok()
        .filter(|&i| i < clocks.len());
    let idx_b = usize::try_from(op.node_b)
        .ok()
        .filter(|&i| i < clocks.len());

    match op.kind {
        OpKind::Tick => {
            if let Some(a) = idx_a {
                let next_val = safe_succ(clocks[a][a]);
                clocks[a][a] = next_val;
                return StepResult {
                    kind: op.kind,
                    node_a: op.node_a,
                    node_b: op.node_b,
                    applied: true,
                    order: None,
                    clock: clocks[a].clone(),
                };
            }
        }
        OpKind::Merge => {
            if let (Some(a), Some(b)) = (idx_a, idx_b) {
                let merged = merge_clocks(&clocks[a], &clocks[b]);
                clocks[a].clone_from(&merged);
                return StepResult {
                    kind: op.kind,
                    node_a: op.node_a,
                    node_b: op.node_b,
                    applied: true,
                    order: None,
                    clock: merged,
                };
            }
        }
        OpKind::Compare => {
            if let (Some(a), Some(b)) = (idx_a, idx_b) {
                let order = compare_clocks(&clocks[a], &clocks[b]);
                return StepResult {
                    kind: op.kind,
                    node_a: op.node_a,
                    node_b: op.node_b,
                    applied: true,
                    order: Some(order),
                    clock: clocks[a].clone(),
                };
            }
        }
    }

    StepResult {
        kind: op.kind,
        node_a: op.node_a,
        node_b: op.node_b,
        applied: false,
        order: None,
        clock: Vec::new(),
    }
}

/// Evaluates a [`SpecInput`] vector clock trace after checking safe-integer bounds.
///
/// # Errors
///
/// Returns an explanatory message if any numeric field exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let n = input.initial_clocks.len();
    let mut clocks: Vec<Vec<u64>> = input
        .initial_clocks
        .iter()
        .map(|row| normalize_clock(n, row))
        .collect();
    let mut steps = Vec::with_capacity(input.operations.len());
    let mut applied_count = 0_u64;
    let mut before_count = 0_u64;
    let mut after_count = 0_u64;
    let mut equal_count = 0_u64;
    let mut concurrent_count = 0_u64;

    for &op in &input.operations {
        let res = step_clock(&mut clocks, op);
        if res.applied {
            applied_count += 1;
        }
        match res.order {
            Some(CausalOrder::Before) => before_count += 1,
            Some(CausalOrder::After) => after_count += 1,
            Some(CausalOrder::Equal) => equal_count += 1,
            Some(CausalOrder::Concurrent) => concurrent_count += 1,
            None => {}
        }
        steps.push(res);
    }

    let node_count =
        u64::try_from(n).map_err(|_| WireError::Range(String::from("nodeCount exceeds u64")))?;
    Ok(SpecOutput {
        node_count,
        final_clocks: clocks,
        steps,
        applied_count,
        before_count,
        after_count,
        equal_count,
        concurrent_count,
    })
}

/// Validates strict unsigned JSON tokens, parses [`SpecInput`], and evaluates it to JSON.
///
/// # Errors
///
/// Returns an explanatory message on non-canonical numbers, unknown or missing keys, type
/// mismatches, or integers exceeding [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
