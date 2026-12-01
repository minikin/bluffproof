from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "aimd-backoff"

EventKind = Literal["ack", "loss"]

_TOP_KEYS = frozenset({"config", "events"})
_CONFIG_KEYS = frozenset(
    {"minCwnd", "maxCwnd", "initSsthresh", "baseBackoffMs", "maxBackoffMs"}
)
_EVENT_KEYS = frozenset({"kind"})

@dataclass(frozen=True, slots=True)
class _State:
    cwnd: int
    ssthresh: int
    retry_count: int
    backoff_ms: int

def _step_state(
    min_cwnd: int,
    max_cwnd: int,
    base_backoff_ms: int,
    max_backoff_ms: int,
    state: _State,
    kind: EventKind,
) -> _State:
    lo_cwnd = min(min_cwnd, max_cwnd)
    lo_backoff = min(base_backoff_ms, max_backoff_ms)

    if kind == "ack":
        if state.cwnd < state.ssthresh:
            doubled = 1 if state.cwnd == 0 else state.cwnd * 2
            next_cwnd = min(max_cwnd, min(state.ssthresh, doubled))
        else:
            next_cwnd = min(max_cwnd, state.cwnd + 1)
        return _State(
            cwnd=next_cwnd,
            ssthresh=state.ssthresh,
            retry_count=0,
            backoff_ms=0,
        )

    next_ssthresh = max(lo_cwnd, state.cwnd // 2)
    next_backoff = (
        lo_backoff
        if state.retry_count == 0
        else min(max_backoff_ms, state.backoff_ms * 2)
    )
    return _State(
        cwnd=lo_cwnd,
        ssthresh=next_ssthresh,
        retry_count=state.retry_count + 1,
        backoff_ms=next_backoff,
    )

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    cfg_raw = check_dict_keys(top["config"], _CONFIG_KEYS, "config")
    min_cwnd = require_safe_uint("config.minCwnd", cfg_raw["minCwnd"])
    max_cwnd = require_safe_uint("config.maxCwnd", cfg_raw["maxCwnd"])
    init_ssthresh = require_safe_uint("config.initSsthresh", cfg_raw["initSsthresh"])
    base_backoff_ms = require_safe_uint("config.baseBackoffMs", cfg_raw["baseBackoffMs"])
    max_backoff_ms = require_safe_uint("config.maxBackoffMs", cfg_raw["maxBackoffMs"])

    events_raw = top["events"]
    if not isinstance(events_raw, list):
        raise ValueError("payload.events must be a list")

    kinds: list[EventKind] = []
    for idx, item in enumerate(events_raw):
        ev_dict = check_dict_keys(item, _EVENT_KEYS, f"events[{idx}]")
        kind_raw = ev_dict["kind"]
        if kind_raw not in ("ack", "loss"):
            raise ValueError(
                f"events[{idx}].kind must be 'ack' or 'loss', got {kind_raw!r}"
            )
        kinds.append(kind_raw)  # type: ignore[arg-type]

    state = _State(
        cwnd=min(min_cwnd, max_cwnd),
        ssthresh=init_ssthresh,
        retry_count=0,
        backoff_ms=0,
    )
    steps: list[dict[str, object]] = []
    ack_count = 0
    loss_count = 0

    for kind in kinds:
        state = _step_state(
            min_cwnd,
            max_cwnd,
            base_backoff_ms,
            max_backoff_ms,
            state,
            kind,
        )
        if kind == "ack":
            ack_count += 1
        else:
            loss_count += 1
        steps.append(
            {
                "kind": kind,
                "cwnd": state.cwnd,
                "ssthresh": state.ssthresh,
                "retryCount": state.retry_count,
                "backoffMs": state.backoff_ms,
            }
        )

    return {
        "finalState": {
            "cwnd": state.cwnd,
            "ssthresh": state.ssthresh,
            "retryCount": state.retry_count,
            "backoffMs": state.backoff_ms,
        },
        "steps": steps,
        "ackCount": ack_count,
        "lossCount": loss_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
