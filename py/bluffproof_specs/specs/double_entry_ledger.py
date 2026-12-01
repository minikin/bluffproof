from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "double-entry-ledger"

TransferStatus = Literal[
    "applied",
    "outOfBounds",
    "selfTransfer",
    "insufficientBalance",
    "balanceOverflow",
]

_TOP_KEYS = frozenset({"initialBalances", "transfers"})
_TRANSFER_KEYS = frozenset({"fromIdx", "toIdx", "amount"})

@dataclass(frozen=True, slots=True)
class Transfer:
    from_idx: int
    to_idx: int
    amount: int

def clamped_total(balances: list[int]) -> int:
    return min(MAX_SAFE_INT, sum(balances))

def step_transfer(balances: list[int], tx: Transfer) -> dict[str, object]:
    if tx.from_idx >= len(balances) or tx.to_idx >= len(balances):
        status: TransferStatus = "outOfBounds"
    elif tx.from_idx == tx.to_idx:
        status = "selfTransfer"
    elif balances[tx.from_idx] < tx.amount:
        status = "insufficientBalance"
    elif balances[tx.to_idx] + tx.amount > MAX_SAFE_INT:
        status = "balanceOverflow"
    else:
        balances[tx.from_idx] -= tx.amount
        balances[tx.to_idx] += tx.amount
        status = "applied"

    return {
        "fromIdx": tx.from_idx,
        "toIdx": tx.to_idx,
        "amount": tx.amount,
        "status": status,
        "applied": status == "applied",
        "balances": list(balances),
    }

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    init_raw = top["initialBalances"]
    if not isinstance(init_raw, list):
        raise ValueError("initialBalances must be a list")
    initial_balances = [
        require_safe_uint(f"initialBalances[{idx}]", val) for idx, val in enumerate(init_raw)
    ]

    tx_raw = top["transfers"]
    if not isinstance(tx_raw, list):
        raise ValueError("transfers must be a list")

    transfers: list[Transfer] = []
    for idx, item in enumerate(tx_raw):
        tx_dict = check_dict_keys(item, _TRANSFER_KEYS, f"transfers[{idx}]")
        transfers.append(
            Transfer(
                from_idx=require_safe_uint(f"transfers[{idx}].fromIdx", tx_dict["fromIdx"]),
                to_idx=require_safe_uint(f"transfers[{idx}].toIdx", tx_dict["toIdx"]),
                amount=require_safe_uint(f"transfers[{idx}].amount", tx_dict["amount"]),
            )
        )

    balances = list(initial_balances)
    initial_total = clamped_total(initial_balances)
    steps: list[dict[str, object]] = []
    applied_count = 0
    rejected_count = 0

    for tx in transfers:
        rec = step_transfer(balances, tx)
        if rec["applied"]:
            applied_count += 1
        else:
            rejected_count += 1
        steps.append(rec)

    return {
        "accountCount": len(initial_balances),
        "finalBalances": balances,
        "initialTotal": initial_total,
        "finalTotal": clamped_total(balances),
        "steps": steps,
        "appliedCount": applied_count,
        "rejectedCount": rejected_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
