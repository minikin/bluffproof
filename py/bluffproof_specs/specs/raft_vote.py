from __future__ import annotations

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "raft-vote"

_TOP_KEYS = frozenset({"initialState", "requests"})
_STATE_KEYS = frozenset({"currentTerm", "votedFor", "lastLogTerm", "lastLogIndex"})
_REQUEST_KEYS = frozenset({"term", "candidateId", "lastLogTerm", "lastLogIndex"})

def _require_option_uint(field: str, value: object) -> int | None:
    if value is None:
        return None
    return require_safe_uint(field, value)

def _is_log_up_to_date(
    st_last_term: int,
    st_last_index: int,
    req_last_term: int,
    req_last_index: int,
) -> bool:
    return req_last_term > st_last_term or (
        req_last_term == st_last_term and req_last_index >= st_last_index
    )

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    st_raw = check_dict_keys(top["initialState"], _STATE_KEYS, "initialState")
    current_term = require_safe_uint("initialState.currentTerm", st_raw["currentTerm"])
    voted_for = _require_option_uint("initialState.votedFor", st_raw["votedFor"])
    last_log_term = require_safe_uint("initialState.lastLogTerm", st_raw["lastLogTerm"])
    last_log_index = require_safe_uint("initialState.lastLogIndex", st_raw["lastLogIndex"])

    reqs_raw = top["requests"]
    if not isinstance(reqs_raw, list):
        raise ValueError("payload.requests must be a list")
    require_safe_uint("requests.length", len(reqs_raw))

    requests: list[tuple[int, int, int, int]] = []
    for idx, req_raw in enumerate(reqs_raw):
        ctx = f"requests[{idx}]"
        req_dict = check_dict_keys(req_raw, _REQUEST_KEYS, ctx)
        requests.append(
            (
                require_safe_uint(f"{ctx}.term", req_dict["term"]),
                require_safe_uint(f"{ctx}.candidateId", req_dict["candidateId"]),
                require_safe_uint(f"{ctx}.lastLogTerm", req_dict["lastLogTerm"]),
                require_safe_uint(f"{ctx}.lastLogIndex", req_dict["lastLogIndex"]),
            )
        )

    decisions: list[dict[str, object]] = []
    granted_count = 0
    denied_count = 0

    for req_term, candidate_id, req_log_term, req_log_index in requests:
        if req_term < current_term:
            denied_count += 1
            decisions.append(
                {
                    "requestTerm": req_term,
                    "candidateId": candidate_id,
                    "responseTerm": current_term,
                    "voteGranted": False,
                    "reason": "staleTerm",
                    "votedForAfter": voted_for,
                }
            )
            continue

        if req_term > current_term:
            current_term = req_term
            voted_for = None

        if voted_for is not None and voted_for != candidate_id:
            denied_count += 1
            decisions.append(
                {
                    "requestTerm": req_term,
                    "candidateId": candidate_id,
                    "responseTerm": current_term,
                    "voteGranted": False,
                    "reason": "alreadyVoted",
                    "votedForAfter": voted_for,
                }
            )
        elif not _is_log_up_to_date(last_log_term, last_log_index, req_log_term, req_log_index):
            denied_count += 1
            decisions.append(
                {
                    "requestTerm": req_term,
                    "candidateId": candidate_id,
                    "responseTerm": current_term,
                    "voteGranted": False,
                    "reason": "staleLog",
                    "votedForAfter": voted_for,
                }
            )
        else:
            voted_for = candidate_id
            granted_count += 1
            decisions.append(
                {
                    "requestTerm": req_term,
                    "candidateId": candidate_id,
                    "responseTerm": current_term,
                    "voteGranted": True,
                    "reason": "none",
                    "votedForAfter": voted_for,
                }
            )

    return {
        "finalState": {
            "currentTerm": current_term,
            "votedFor": voted_for,
            "lastLogTerm": last_log_term,
            "lastLogIndex": last_log_index,
        },
        "decisions": decisions,
        "grantedCount": granted_count,
        "deniedCount": denied_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
