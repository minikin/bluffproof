# Spec 35: Atomic Double-Entry Ledger

**Status:** Implemented
**Module:** `formal/Specs/DoubleEntryLedger.lean`, `src/specs/double_entry_ledger.rs`, `ts/specs/doubleEntryLedger.ts`, `py/bluffproof_specs/specs/double_entry_ledger.py`.

## Context

Double-entry ledgers transfer balances between indexed accounts while holding total value constant. Validation checks must execute in strict precedence order so invalid transfers leave all accounts untouched, and destination overflow must check `balances[toIdx] + amount > 9007199254740991` in wide arithmetic before mutating balances.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. Destination overflow checks and total balance sums widen to `Nat`, `u128`, `BigInt`, or Python `int` before clamping `initialTotal` and `finalTotal` to `9007199254740991`.

- `TransferStatus`: `"applied" | "outOfBounds" | "selfTransfer" | "insufficientBalance" | "balanceOverflow"`
- `Transfer`: `{ "fromIdx": uint, "toIdx": uint, "amount": uint }`
- `TransferStep`: `{ "fromIdx": uint, "toIdx": uint, "amount": uint, "status": TransferStatus, "applied": bool, "balances": uint[] }`
- `SpecInput`: `{ "initialBalances": uint[], "transfers": Transfer[] }`
- `SpecOutput`: `{ "accountCount": uint, "finalBalances": uint[], "initialTotal": uint, "finalTotal": uint, "steps": TransferStep[], "appliedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Account shape):** `accountCount = initialBalances.length`, and every step preserves `balances.length == accountCount`.
- **Rule 2 (Guard precedence):** For `balances` of length `n` and `{ fromIdx, toIdx, amount }`, check in order:
  1. If `fromIdx >= n` or `toIdx >= n`, emit `"outOfBounds"`.
  2. Else if `fromIdx == toIdx`, emit `"selfTransfer"`.
  3. Else if `balances[fromIdx] < amount`, emit `"insufficientBalance"`.
  4. Else if `balances[toIdx] + amount > 9007199254740991`, emit `"balanceOverflow"`.
  5. Else emit `"applied"`.
- **Rule 3 (Atomic update):** On `"applied"`, subtract `amount` from `balances[fromIdx]` and add `amount` to `balances[toIdx]`. Keep other balances untouched with `applied = true`. Rejected transfers leave all balances unchanged with `applied = false`.
- **Rule 4 (Sum conservation and bounds):** Over unbounded integers, `sum(finalBalances) == sum(initialBalances)`. `initialTotal` and `finalTotal` clamp `sum(balances)` to `9007199254740991` so `finalTotal == initialTotal`. Every balance stays in `0 .. 9007199254740991`, and `appliedCount + rejectedCount == transfers.length`.

## Acceptance tests

### Scenario: Transfer precedence across self-transfer, low balance, and out-of-bounds

```text
Given initialBalances = [100, 40, 10]
When  evaluating:
      1. { fromIdx: 0, toIdx: 1, amount: 35 }
      2. { fromIdx: 1, toIdx: 1, amount: 5 }
      3. { fromIdx: 2, toIdx: 0, amount: 11 }
      4. { fromIdx: 0, toIdx: 3, amount: 5 }
      5. { fromIdx: 1, toIdx: 2, amount: 25 }
Then  step 1 applies -> [65, 75, 10]
And   step 2 rejects "selfTransfer", step 3 rejects "insufficientBalance", step 4 rejects "outOfBounds"
And   step 5 applies -> [65, 50, 35]
And   accountCount = 3, initialTotal = 150, finalTotal = 150, appliedCount = 2, rejectedCount = 3
```

### Scenario: Zero-amount transfer and credit ceiling overflow guard

```text
Given initialBalances = [20, 9007199254740985]
When  evaluating [{ fromIdx: 0, toIdx: 1, amount: 0 }, { fromIdx: 0, toIdx: 1, amount: 10 }, { fromIdx: 0, toIdx: 1, amount: 6 }]
Then  step 1 applies keeping [20, 9007199254740985]
And   step 2 rejects "balanceOverflow"
And   step 3 applies -> [14, 9007199254740991]
And   initialTotal = 9007199254740991, finalTotal = 9007199254740991, appliedCount = 2, rejectedCount = 1
```

### Scenario: Empty account table

```text
Given initialBalances = [], transfers = [{ fromIdx: 0, toIdx: 1, amount: 5 }]
Then  step 1 rejects "outOfBounds", accountCount = 0, finalBalances = [], initialTotal = 0, finalTotal = 0, appliedCount = 0, rejectedCount = 1
```
