from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "circuit-breaker"

EventKind = Literal["probe", "success", "failure"]
BreakerState = Literal["closed", "open", "halfOpen"]

_TOP_KEYS = frozenset({"config", "events"})
_CONFIG_KEYS = frozenset({"failureThreshold", "openTimeoutMs", "halfOpenSuccesses"})
_EVENT_KEYS = frozenset({"kind", "timestampMs"})

@dataclass(frozen=True, slots=True)
class _Snapshot:
    state: BreakerState
    consecutive_failures: int
    half_open_successes: int
    opened_at_ms: int
    last_timestamp_ms: int

def _eff_failure_threshold(failure_threshold: int) -> int:
    return 1 if failure_threshold == 0 else failure_threshold

def _eff_half_open_successes(half_open_successes: int) -> int:
    return 1 if half_open_successes == 0 else half_open_successes

def _advance_cooldown(
    open_timeout_ms: int,
    st_snap: _Snapshot,
    now_ms: int,
) -> _Snapshot:
    eff_time = max(st_snap.last_timestamp_ms, now_ms)
    if st_snap.state == "open" and st_snap.opened_at_ms + open_timeout_ms <= eff_time:
        return _Snapshot(
            state="halfOpen",
            consecutive_failures=0,
            half_open_successes=0,
            opened_at_ms=0,
            last_timestamp_ms=eff_time,
        )
    return _Snapshot(
        state=st_snap.state,
        consecutive_failures=st_snap.consecutive_failures,
        half_open_successes=st_snap.half_open_successes,
        opened_at_ms=st_snap.opened_at_ms,
        last_timestamp_ms=eff_time,
    )

def _mk_decision(
    kind: EventKind,
    eff_time: int,
    allowed: bool,
    snap: _Snapshot,
) -> dict[str, object]:
    return {
        "kind": kind,
        "effectiveTimeMs": eff_time,
        "allowed": allowed,
        "stateAfter": snap.state,
        "consecutiveFailures": snap.consecutive_failures,
        "halfOpenSuccesses": snap.half_open_successes,
    }

def _step(
    failure_threshold: int,
    open_timeout_ms: int,
    half_open_successes: int,
    st_snap: _Snapshot,
    kind: EventKind,
    timestamp_ms: int,
) -> tuple[_Snapshot, dict[str, object], bool, bool]:
    pre = _advance_cooldown(open_timeout_ms, st_snap, timestamp_ms)
    eff_time = pre.last_timestamp_ms
    if pre.state == "open":
        return (pre, _mk_decision(kind, eff_time, False, pre), False, False)

    if pre.state == "closed":
        if kind == "probe":
            return (pre, _mk_decision(kind, eff_time, True, pre), False, False)
        if kind == "success":
            nxt = _Snapshot("closed", 0, 0, 0, eff_time)
            return (nxt, _mk_decision(kind, eff_time, True, nxt), False, False)
        next_failures = pre.consecutive_failures + 1
        if next_failures >= _eff_failure_threshold(failure_threshold):
            nxt = _Snapshot("open", 0, 0, eff_time, eff_time)
            return (nxt, _mk_decision(kind, eff_time, True, nxt), True, False)
        nxt = _Snapshot("closed", next_failures, 0, 0, eff_time)
        return (nxt, _mk_decision(kind, eff_time, True, nxt), False, False)

    if kind == "probe":
        return (pre, _mk_decision(kind, eff_time, True, pre), False, False)
    if kind == "success":
        next_successes = pre.half_open_successes + 1
        if next_successes >= _eff_half_open_successes(half_open_successes):
            nxt = _Snapshot("closed", 0, 0, 0, eff_time)
            return (nxt, _mk_decision(kind, eff_time, True, nxt), False, True)
        nxt = _Snapshot("halfOpen", 0, next_successes, 0, eff_time)
        return (nxt, _mk_decision(kind, eff_time, True, nxt), False, False)
    nxt = _Snapshot("open", 0, 0, eff_time, eff_time)
    return (nxt, _mk_decision(kind, eff_time, True, nxt), True, False)

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    cfg_raw = check_dict_keys(top["config"], _CONFIG_KEYS, "config")
    failure_threshold = require_safe_uint(
        "config.failureThreshold", cfg_raw["failureThreshold"]
    )
    open_timeout_ms = require_safe_uint(
        "config.openTimeoutMs", cfg_raw["openTimeoutMs"]
    )
    half_open_successes = require_safe_uint(
        "config.halfOpenSuccesses", cfg_raw["halfOpenSuccesses"]
    )

    events_raw = top["events"]
    if not isinstance(events_raw, list):
        raise ValueError("payload.events must be a list")

    parsed_events: list[tuple[EventKind, int]] = []
    for idx, item in enumerate(events_raw):
        ev_dict = check_dict_keys(item, _EVENT_KEYS, f"events[{idx}]")
        kind_raw = ev_dict["kind"]
        if kind_raw not in ("probe", "success", "failure"):
            raise ValueError(
                f"events[{idx}].kind must be 'probe', 'success', or 'failure', got {kind_raw!r}"
            )
        kind: EventKind = kind_raw  # type: ignore[assignment]
        ts = require_safe_uint(f"events[{idx}].timestampMs", ev_dict["timestampMs"])
        parsed_events.append((kind, ts))

    state = _Snapshot("closed", 0, 0, 0, 0)
    decisions: list[dict[str, object]] = []
    allowed_count = 0
    rejected_count = 0
    trip_count = 0
    recovery_count = 0

    for kind, ts in parsed_events:
        state, dec, tripped, recovered = _step(
            failure_threshold,
            open_timeout_ms,
            half_open_successes,
            state,
            kind,
            ts,
        )
        if dec["allowed"]:
            allowed_count += 1
        else:
            rejected_count += 1
        if tripped:
            trip_count += 1
        if recovered:
            recovery_count += 1
        decisions.append(dec)

    return {
        "finalState": {
            "state": state.state,
            "consecutiveFailures": state.consecutive_failures,
            "halfOpenSuccesses": state.half_open_successes,
            "openedAtMs": state.opened_at_ms,
            "lastTimestampMs": state.last_timestamp_ms,
        },
        "decisions": decisions,
        "allowedCount": allowed_count,
        "rejectedCount": rejected_count,
        "tripCount": trip_count,
        "recoveryCount": recovery_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
