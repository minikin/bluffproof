from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "snowflake-id"

MAX_REL_TS = 34_359_738_367
MAX_WORKER_ID = 255
MAX_SEQ_CAP = 1_023
_WORKER_SHIFT = 1_024
_TS_SHIFT = 262_144

AllocOutcome = Literal["allocated", "overflow"]

_TOP_KEYS = frozenset({"config", "requests"})
_CONFIG_KEYS = frozenset({"epochMs", "workerId", "initialTimeMs", "maxSeq"})
_REQUEST_KEYS = frozenset({"requestId", "timestampMs"})

@dataclass(frozen=True, slots=True)
class Config:
    epoch_ms: int
    worker_id: int
    initial_time_ms: int
    max_seq: int

@dataclass(frozen=True, slots=True)
class AllocRequest:
    request_id: int
    timestamp_ms: int

@dataclass(frozen=True, slots=True)
class AllocDecision:
    request_id: int
    outcome: AllocOutcome
    id: int
    timestamp_ms: int
    seq: int

@dataclass(frozen=True, slots=True)
class AllocatorState:
    worker_id: int
    max_seq: int
    next_ms: int
    next_seq: int
    exhausted: bool

def init_state(config: Config) -> AllocatorState:
    return AllocatorState(
        worker_id=min(config.worker_id, MAX_WORKER_ID),
        max_seq=min(config.max_seq, MAX_SEQ_CAP),
        next_ms=max(config.initial_time_ms, config.epoch_ms),
        next_seq=0,
        exhausted=False,
    )

def pack_id(rel_ts: int, worker_id: int, seq: int) -> int:
    return rel_ts * _TS_SHIFT + worker_id * _WORKER_SHIFT + seq

def step(config: Config, state: AllocatorState, req: AllocRequest) -> tuple[AllocatorState, AllocDecision]:
    if state.exhausted:
        return (
            state,
            AllocDecision(
                request_id=req.request_id,
                outcome="overflow",
                id=0,
                timestamp_ms=state.next_ms,
                seq=state.next_seq,
            ),
        )

    min_allowed_ms = max(state.next_ms, config.epoch_ms)
    cand_ms = max(min_allowed_ms, req.timestamp_ms)
    cand_seq = state.next_seq if cand_ms == state.next_ms else 0
    rel_ts = cand_ms - config.epoch_ms

    if rel_ts <= MAX_REL_TS and cand_seq <= state.max_seq:
        new_id = pack_id(rel_ts, state.worker_id, cand_seq)
        if cand_seq < state.max_seq:
            next_state = AllocatorState(
                worker_id=state.worker_id,
                max_seq=state.max_seq,
                next_ms=cand_ms,
                next_seq=cand_seq + 1,
                exhausted=False,
            )
        elif cand_ms < MAX_SAFE_INT and rel_ts < MAX_REL_TS:
            next_state = AllocatorState(
                worker_id=state.worker_id,
                max_seq=state.max_seq,
                next_ms=cand_ms + 1,
                next_seq=0,
                exhausted=False,
            )
        else:
            next_state = AllocatorState(
                worker_id=state.worker_id,
                max_seq=state.max_seq,
                next_ms=cand_ms,
                next_seq=cand_seq,
                exhausted=True,
            )
        return (
            next_state,
            AllocDecision(
                request_id=req.request_id,
                outcome="allocated",
                id=new_id,
                timestamp_ms=cand_ms,
                seq=cand_seq,
            ),
        )

    return (
        state,
        AllocDecision(
            request_id=req.request_id,
            outcome="overflow",
            id=0,
            timestamp_ms=cand_ms,
            seq=cand_seq,
        ),
    )

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    cfg_raw = check_dict_keys(top["config"], _CONFIG_KEYS, "config")
    reqs_raw = top["requests"]
    if not isinstance(reqs_raw, list):
        raise ValueError("requests must be a list")

    cfg = Config(
        epoch_ms=require_safe_uint("config.epochMs", cfg_raw["epochMs"]),
        worker_id=require_safe_uint("config.workerId", cfg_raw["workerId"]),
        initial_time_ms=require_safe_uint("config.initialTimeMs", cfg_raw["initialTimeMs"]),
        max_seq=require_safe_uint("config.maxSeq", cfg_raw["maxSeq"]),
    )
    reqs: list[AllocRequest] = []
    for idx, item in enumerate(reqs_raw):
        item_dict = check_dict_keys(item, _REQUEST_KEYS, f"requests[{idx}]")
        reqs.append(
            AllocRequest(
                request_id=require_safe_uint(f"requests[{idx}].requestId", item_dict["requestId"]),
                timestamp_ms=require_safe_uint(
                    f"requests[{idx}].timestampMs", item_dict["timestampMs"]
                ),
            )
        )

    state = init_state(cfg)
    decisions: list[dict[str, object]] = []
    allocated_count = 0
    overflow_count = 0

    for req in reqs:
        state, dec = step(cfg, state, req)
        if dec.outcome == "allocated":
            allocated_count += 1
        else:
            overflow_count += 1
        decisions.append(
            {
                "requestId": dec.request_id,
                "outcome": dec.outcome,
                "id": dec.id,
                "timestampMs": dec.timestamp_ms,
                "seq": dec.seq,
            }
        )

    return {
        "finalState": {
            "workerId": state.worker_id,
            "maxSeq": state.max_seq,
            "nextMs": state.next_ms,
            "nextSeq": state.next_seq,
            "exhausted": state.exhausted,
        },
        "decisions": decisions,
        "allocatedCount": allocated_count,
        "overflowCount": overflow_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
