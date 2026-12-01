from __future__ import annotations

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "totp-window"

_TOP_KEYS = frozenset({"config", "attempts"})
_CONFIG_KEYS = frozenset({"stepSec", "windowSteps", "lastAcceptedStep"})
_ATTEMPT_KEYS = frozenset({"nowSec", "candidateStep"})

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    cfg = check_dict_keys(top["config"], _CONFIG_KEYS, "config")
    step_sec = require_safe_uint("config.stepSec", cfg["stepSec"])
    window_steps = require_safe_uint("config.windowSteps", cfg["windowSteps"])
    last_accepted_step = require_safe_uint("config.lastAcceptedStep", cfg["lastAcceptedStep"])

    raw_attempts = top["attempts"]
    if not isinstance(raw_attempts, list):
        raise ValueError("payload.attempts must be a list")
    require_safe_uint("attempts.length", len(raw_attempts))

    attempts: list[tuple[int, int]] = []
    for idx, raw_attempt in enumerate(raw_attempts):
        ctx = f"attempts[{idx}]"
        item = check_dict_keys(raw_attempt, _ATTEMPT_KEYS, ctx)
        attempts.append(
            (
                require_safe_uint(f"{ctx}.nowSec", item["nowSec"]),
                require_safe_uint(f"{ctx}.candidateStep", item["candidateStep"]),
            )
        )

    decisions: list[dict[str, object]] = []
    accepted_count = 0
    rejected_count = 0

    for now_sec, candidate_step in attempts:
        if step_sec == 0:
            rejected_count += 1
            decisions.append(
                {
                    "nowSec": now_sec,
                    "currentStep": 0,
                    "candidateStep": candidate_step,
                    "windowStart": 0,
                    "windowEnd": 0,
                    "absDrift": 0,
                    "accepted": False,
                    "reason": "invalidConfig",
                    "lastAcceptedStepAfter": last_accepted_step,
                }
            )
            continue

        current_step = now_sec // step_sec
        window_start = max(0, current_step - window_steps)
        window_end_exact = current_step + window_steps
        window_end = min(MAX_SAFE_INT, window_end_exact)
        abs_drift = abs(candidate_step - current_step)
        in_window = window_start <= candidate_step <= window_end_exact

        if not in_window:
            rejected_count += 1
            decisions.append(
                {
                    "nowSec": now_sec,
                    "currentStep": current_step,
                    "candidateStep": candidate_step,
                    "windowStart": window_start,
                    "windowEnd": window_end,
                    "absDrift": abs_drift,
                    "accepted": False,
                    "reason": "outOfWindow",
                    "lastAcceptedStepAfter": last_accepted_step,
                }
            )
        elif candidate_step <= last_accepted_step:
            rejected_count += 1
            decisions.append(
                {
                    "nowSec": now_sec,
                    "currentStep": current_step,
                    "candidateStep": candidate_step,
                    "windowStart": window_start,
                    "windowEnd": window_end,
                    "absDrift": abs_drift,
                    "accepted": False,
                    "reason": "replay",
                    "lastAcceptedStepAfter": last_accepted_step,
                }
            )
        else:
            last_accepted_step = candidate_step
            accepted_count += 1
            decisions.append(
                {
                    "nowSec": now_sec,
                    "currentStep": current_step,
                    "candidateStep": candidate_step,
                    "windowStart": window_start,
                    "windowEnd": window_end,
                    "absDrift": abs_drift,
                    "accepted": True,
                    "reason": "accepted",
                    "lastAcceptedStepAfter": last_accepted_step,
                }
            )

    return {
        "finalState": {"lastAcceptedStep": last_accepted_step},
        "decisions": decisions,
        "acceptedCount": accepted_count,
        "rejectedCount": rejected_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
