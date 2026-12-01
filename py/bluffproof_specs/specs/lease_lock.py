from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "lease-lock"

LeaseOpKind = Literal["acquire", "renew", "release"]
LeaseOutcome = Literal["acquired", "renewed", "released", "rejected"]

_TOP_KEYS = frozenset({"operations"})
_OP_KEYS = frozenset({"op", "clientId", "nowMs", "ttlMs"})
_VALID_OPS = frozenset({"acquire", "renew", "release"})

@dataclass(frozen=True, slots=True)
class LeaseOp:
    op: LeaseOpKind
    client_id: int
    now_ms: int
    ttl_ms: int

@dataclass(frozen=True, slots=True)
class LeaseState:
    held: bool
    owner_id: int
    fence_token: int
    expires_at_ms: int
    last_time_ms: int

@dataclass(frozen=True, slots=True)
class LeaseDecision:
    op: LeaseOpKind
    client_id: int
    outcome: LeaseOutcome
    held: bool
    owner_id: int
    fence_token: int
    expires_at_ms: int
    effective_time_ms: int

def init_state() -> LeaseState:
    return LeaseState(
        held=False,
        owner_id=0,
        fence_token=0,
        expires_at_ms=0,
        last_time_ms=0,
    )

def _normalize_state(state: LeaseState, now_ms: int) -> LeaseState:
    eff_now_ms = max(state.last_time_ms, now_ms)
    if state.held and state.expires_at_ms <= eff_now_ms:
        return LeaseState(
            held=False,
            owner_id=0,
            fence_token=state.fence_token,
            expires_at_ms=0,
            last_time_ms=eff_now_ms,
        )
    return LeaseState(
        held=state.held,
        owner_id=state.owner_id,
        fence_token=state.fence_token,
        expires_at_ms=state.expires_at_ms,
        last_time_ms=eff_now_ms,
    )

def _make_decision(op: LeaseOp, outcome: LeaseOutcome, state: LeaseState) -> LeaseDecision:
    return LeaseDecision(
        op=op.op,
        client_id=op.client_id,
        outcome=outcome,
        held=state.held,
        owner_id=state.owner_id,
        fence_token=state.fence_token,
        expires_at_ms=state.expires_at_ms,
        effective_time_ms=state.last_time_ms,
    )

def step(state: LeaseState, op: LeaseOp) -> tuple[LeaseState, LeaseDecision]:
    base = _normalize_state(state, op.now_ms)
    eff_now_ms = base.last_time_ms
    next_expires = min(MAX_SAFE_INT, eff_now_ms + op.ttl_ms)

    if op.op == "acquire":
        if not base.held and eff_now_ms < next_expires:
            next_state = LeaseState(
                held=True,
                owner_id=op.client_id,
                fence_token=base.fence_token + 1,
                expires_at_ms=next_expires,
                last_time_ms=eff_now_ms,
            )
            return next_state, _make_decision(op, "acquired", next_state)
        return base, _make_decision(op, "rejected", base)

    if op.op == "renew":
        if base.held and base.owner_id == op.client_id and eff_now_ms < next_expires:
            next_state = LeaseState(
                held=True,
                owner_id=base.owner_id,
                fence_token=base.fence_token,
                expires_at_ms=next_expires,
                last_time_ms=eff_now_ms,
            )
            return next_state, _make_decision(op, "renewed", next_state)
        return base, _make_decision(op, "rejected", base)

    if base.held and base.owner_id == op.client_id:
        next_state = LeaseState(
            held=False,
            owner_id=0,
            fence_token=base.fence_token,
            expires_at_ms=0,
            last_time_ms=eff_now_ms,
        )
        return next_state, _make_decision(op, "released", next_state)
    return base, _make_decision(op, "rejected", base)

def _state_to_dict(state: LeaseState) -> dict[str, object]:
    return {
        "held": state.held,
        "ownerId": state.owner_id,
        "fenceToken": state.fence_token,
        "expiresAtMs": state.expires_at_ms,
        "lastTimeMs": state.last_time_ms,
    }

def _decision_to_dict(dec: LeaseDecision) -> dict[str, object]:
    return {
        "op": dec.op,
        "clientId": dec.client_id,
        "outcome": dec.outcome,
        "held": dec.held,
        "ownerId": dec.owner_id,
        "fenceToken": dec.fence_token,
        "expiresAtMs": dec.expires_at_ms,
        "effectiveTimeMs": dec.effective_time_ms,
    }

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    ops_raw = top["operations"]
    if not isinstance(ops_raw, list):
        raise ValueError("operations must be a list")

    ops: list[LeaseOp] = []
    for idx, item in enumerate(ops_raw):
        item_dict = check_dict_keys(item, _OP_KEYS, f"operations[{idx}]")
        op_kind = item_dict["op"]
        if not isinstance(op_kind, str) or op_kind not in _VALID_OPS:
            raise ValueError(f"operations[{idx}].op must be acquire, renew, or release")
        kind: LeaseOpKind = op_kind  # type: ignore[assignment]
        ops.append(
            LeaseOp(
                op=kind,
                client_id=require_safe_uint(f"operations[{idx}].clientId", item_dict["clientId"]),
                now_ms=require_safe_uint(f"operations[{idx}].nowMs", item_dict["nowMs"]),
                ttl_ms=require_safe_uint(f"operations[{idx}].ttlMs", item_dict["ttlMs"]),
            )
        )

    state = init_state()
    decisions: list[dict[str, object]] = []
    acquired_count = 0
    renewed_count = 0
    released_count = 0
    rejected_count = 0

    for op in ops:
        state, dec = step(state, op)
        if dec.outcome == "acquired":
            acquired_count += 1
        elif dec.outcome == "renewed":
            renewed_count += 1
        elif dec.outcome == "released":
            released_count += 1
        else:
            rejected_count += 1
        decisions.append(_decision_to_dict(dec))

    return {
        "finalState": _state_to_dict(state),
        "decisions": decisions,
        "acquiredCount": acquired_count,
        "renewedCount": renewed_count,
        "releasedCount": released_count,
        "rejectedCount": rejected_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
