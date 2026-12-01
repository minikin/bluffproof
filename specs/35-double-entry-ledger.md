# Spec 35: Atomic Double-Entry Ledger

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

Double-entry ledgers move value between indexed accounts without creating or destroying funds. Each transfer either debits the source account and credits the destination account atomically or rejects the operation with every balance intact. All four implementations must agree on validation precedence, atomic rejection, unbounded sum conservation, and safe-integer overflow guards.

## Wire Contract

All numeric fields and array elements are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Implementations must use `u128` (Rust), `BigInt` (TypeScript), `int` (Python), or `Nat` (Lean) when checking destination credit limits and summing balances before clamping wire totals to `9007199254740991`. Field names use `camelCase` in JSON:

- `TransferStatus`: `"applied" | "outOfBounds" | "selfTransfer" | "insufficientBalance" | "balanceOverflow"`
- `Transfer`: `{ "fromIdx": uint, "toIdx": uint, "amount": uint }`
- `TransferStep`: `{ "fromIdx": uint, "toIdx": uint, "amount": uint, "status": TransferStatus, "applied": bool, "balances": uint[] }`
- `SpecInput`: `{ "initialBalances": uint[], "transfers": Transfer[] }`
- `SpecOutput`: `{ "accountCount": uint, "finalBalances": uint[], "initialTotal": uint, "finalTotal": uint, "steps": TransferStep[], "appliedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Account shape):** Set `accountCount` to `initialBalances.length`. Every step preserves `balances.length == accountCount`.
- **Rule 2 (Validation precedence):** Given current `balances` of length `n` and transfer `{ fromIdx, toIdx, amount }`, apply rejection guards in order:
  1. If `fromIdx >= n` or `toIdx >= n`, emit `status = "outOfBounds"`.
  2. Otherwise if `fromIdx == toIdx`, emit `status = "selfTransfer"`.
  3. Otherwise if `balances[fromIdx] < amount`, emit `status = "insufficientBalance"`.
  4. Otherwise if `balances[toIdx] + amount > 9007199254740991`, emit `status = "balanceOverflow"`.
  5. Otherwise emit `status = "applied"`.
- **Rule 3 (Atomic debit and credit):** When `status == "applied"`, debit `amount` from `balances[fromIdx]` and credit `amount` to `balances[toIdx]`. Keep every other account unchanged and set `applied = true`. When `status != "applied"`, keep all balances unchanged and set `applied = false`.
- **Rule 4 (Balance conservation and safe bounds):** Across every step and across the entire trace, `sum(finalBalances) == sum(initialBalances)` over unbounded integers. Wire fields `initialTotal` and `finalTotal` clamp `sum(balances)` to `min(9007199254740991, sum(balances))`, so `finalTotal == initialTotal`. Every balance in `finalBalances` and in each `step.balances` remains in `0 .. 9007199254740991`.
- **Rule 5 (Step parity and accounting):** Every `TransferStep` copies the post-step `balances` vector and sets `applied == (status == "applied")`. Output `steps` preserves input `transfers` order (`steps.length == transfers.length`), and `appliedCount + rejectedCount == transfers.length`.

## Acceptance Scenarios

### Scenario 1: Applied transfers, self-transfer, insufficient funds, and out-of-bounds index

- **Given** `initialBalances = [100, 40, 10]` and `transfers`:
  1. `{ fromIdx: 0, toIdx: 1, amount: 35 }`
  2. `{ fromIdx: 1, toIdx: 1, amount: 5 }`
  3. `{ fromIdx: 2, toIdx: 0, amount: 11 }`
  4. `{ fromIdx: 0, toIdx: 3, amount: 5 }`
  5. `{ fromIdx: 1, toIdx: 2, amount: 25 }`
- **Then** step 1 applies (`[65, 75, 10]`), step 2 rejects `"selfTransfer"`, step 3 rejects `"insufficientBalance"`, step 4 rejects `"outOfBounds"`, and step 5 applies (`[65, 50, 35]`). Output reports `accountCount = 3`, `initialTotal = 150`, `finalTotal = 150`, `appliedCount = 2`, and `rejectedCount = 3`.

### Scenario 2: Zero-amount transfer and safe-integer credit overflow guard

- **Given** `initialBalances = [20, 9007199254740985]` and `transfers`:
  1. `{ fromIdx: 0, toIdx: 1, amount: 0 }`
  2. `{ fromIdx: 0, toIdx: 1, amount: 10 }`
  3. `{ fromIdx: 0, toIdx: 1, amount: 6 }`
- **Then** step 1 applies as a no-op keeping `[20, 9007199254740985]`, step 2 rejects `"balanceOverflow"` because `9007199254740985 + 10 > 9007199254740991`, and step 3 applies to reach `[14, 9007199254740991]`. Both `initialTotal` and `finalTotal` clamp to `9007199254740991` while preserving the exact sum `9007199254741005`. Final counts are `appliedCount = 2` and `rejectedCount = 1`.

### Scenario 3: Empty account list

- **Given** `initialBalances = []` and `transfers = [{ fromIdx: 0, toIdx: 1, amount: 5 }]`.
- **Then** step 1 rejects `"outOfBounds"`, `accountCount = 0`, `finalBalances = []`, `initialTotal = 0`, `finalTotal = 0`, `appliedCount = 0`, and `rejectedCount = 1`.
