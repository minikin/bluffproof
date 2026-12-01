from __future__ import annotations

from dataclasses import dataclass

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "interval-merge"

_TOP_KEYS = frozenset({"intervals"})
_INTERVAL_KEYS = frozenset({"start", "stop"})

@dataclass(frozen=True, slots=True)
class Interval:
    start: int
    stop: int

def normalize_intervals(intervals: list[Interval]) -> tuple[list[Interval], int]:
    valid = [iv for iv in intervals if iv.start < iv.stop]
    kept_count = len(valid)
    valid.sort(key=lambda iv: (iv.start, iv.stop))

    merged: list[Interval] = []
    for iv in valid:
        if merged and iv.start <= merged[-1].stop:
            last = merged[-1]
            merged[-1] = Interval(start=last.start, stop=max(last.stop, iv.stop))
        else:
            merged.append(iv)
    return merged, kept_count

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    raw_intervals = top["intervals"]
    if not isinstance(raw_intervals, list):
        raise ValueError("intervals must be a list")

    intervals: list[Interval] = []
    for idx, item in enumerate(raw_intervals):
        iv_dict = check_dict_keys(item, _INTERVAL_KEYS, f"intervals[{idx}]")
        intervals.append(
            Interval(
                start=require_safe_uint(f"intervals[{idx}].start", iv_dict["start"]),
                stop=require_safe_uint(f"intervals[{idx}].stop", iv_dict["stop"]),
            )
        )

    merged, kept_count = normalize_intervals(intervals)
    input_count = len(intervals)
    total_covered = sum(iv.stop - iv.start for iv in merged)

    return {
        "merged": [{"start": iv.start, "stop": iv.stop} for iv in merged],
        "inputCount": input_count,
        "keptCount": kept_count,
        "droppedCount": input_count - kept_count,
        "mergedCount": len(merged),
        "totalCovered": total_covered,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
