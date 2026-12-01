from __future__ import annotations

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "two-phase-commit"

_TOP_KEYS = frozenset({"participantCount", "events"})
_EVENT_KEYS = frozenset({"kind", "participantId"})
_EVENT_KINDS = frozenset({"startPrepare", "voteYes", "voteNo", "timeout"})

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    participant_count = require_safe_uint("participantCount", top["participantCount"])

    events_raw = top["events"]
    if not isinstance(events_raw, list):
        raise ValueError("payload.events must be a list")
    require_safe_uint("events.length", len(events_raw))

    events: list[tuple[str, int]] = []
    for idx, ev_raw in enumerate(events_raw):
        ctx = f"events[{idx}]"
        ev_dict = check_dict_keys(ev_raw, _EVENT_KEYS, ctx)
        kind = ev_dict["kind"]
        if not isinstance(kind, str) or kind not in _EVENT_KINDS:
            raise ValueError(
                f"{ctx}.kind must be 'startPrepare', 'voteYes', 'voteNo', or 'timeout'"
            )
        pid = require_safe_uint(f"{ctx}.participantId", ev_dict["participantId"])
        events.append((kind, pid))

    phase = "init"
    yes_voters: list[int] = []
    no_voters: list[int] = []
    timed_out = False
    decisions: list[dict[str, object]] = []
    applied_count = 0
    ignored_count = 0

    for kind, pid in events:
        yes_len = len(yes_voters)
        if phase in ("committed", "aborted"):
            ignored_count += 1
            decisions.append(
                {
                    "kind": kind,
                    "participantId": pid,
                    "applied": False,
                    "phaseAfter": phase,
                    "yesCount": yes_len,
                }
            )
        elif phase == "init":
            if kind == "startPrepare":
                phase = "preparing"
                applied_count += 1
                decisions.append(
                    {
                        "kind": kind,
                        "participantId": pid,
                        "applied": True,
                        "phaseAfter": phase,
                        "yesCount": yes_len,
                    }
                )
            else:
                ignored_count += 1
                decisions.append(
                    {
                        "kind": kind,
                        "participantId": pid,
                        "applied": False,
                        "phaseAfter": phase,
                        "yesCount": yes_len,
                    }
                )
        else:
            if kind == "startPrepare":
                ignored_count += 1
                decisions.append(
                    {
                        "kind": kind,
                        "participantId": pid,
                        "applied": False,
                        "phaseAfter": phase,
                        "yesCount": yes_len,
                    }
                )
            elif kind == "timeout":
                phase = "aborted"
                timed_out = True
                applied_count += 1
                decisions.append(
                    {
                        "kind": kind,
                        "participantId": pid,
                        "applied": True,
                        "phaseAfter": phase,
                        "yesCount": yes_len,
                    }
                )
            elif kind == "voteNo":
                if pid < participant_count:
                    if pid not in no_voters:
                        no_voters.append(pid)
                    phase = "aborted"
                    applied_count += 1
                    decisions.append(
                        {
                            "kind": kind,
                            "participantId": pid,
                            "applied": True,
                            "phaseAfter": phase,
                            "yesCount": yes_len,
                        }
                    )
                else:
                    ignored_count += 1
                    decisions.append(
                        {
                            "kind": kind,
                            "participantId": pid,
                            "applied": False,
                            "phaseAfter": phase,
                            "yesCount": yes_len,
                        }
                    )
            else:
                if pid < participant_count and pid not in yes_voters:
                    yes_voters.append(pid)
                    next_yes = len(yes_voters)
                    if next_yes == participant_count:
                        phase = "committed"
                    applied_count += 1
                    decisions.append(
                        {
                            "kind": kind,
                            "participantId": pid,
                            "applied": True,
                            "phaseAfter": phase,
                            "yesCount": next_yes,
                        }
                    )
                else:
                    ignored_count += 1
                    decisions.append(
                        {
                            "kind": kind,
                            "participantId": pid,
                            "applied": False,
                            "phaseAfter": phase,
                            "yesCount": yes_len,
                        }
                    )

    return {
        "finalState": {
            "phase": phase,
            "yesVoters": yes_voters,
            "noVoters": no_voters,
            "timedOut": timed_out,
        },
        "decisions": decisions,
        "appliedCount": applied_count,
        "ignoredCount": ignored_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
