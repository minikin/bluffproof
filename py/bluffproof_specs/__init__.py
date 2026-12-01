from dataclasses import dataclass
from typing import Literal, TypedDict

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

Outcome = Literal["allowed", "denied", "duplicate"]

_CONFIG_KEYS = frozenset({"capacity", "initialTokens", "refillPerMs", "initialTimeMs"})
_REQUEST_KEYS = frozenset({"requestId", "timestampMs", "cost"})
_TOP_KEYS = frozenset({"config", "requests"})


@dataclass(frozen=True, slots=True)
class Config:
    capacity: int
    initial_tokens: int
    refill_per_ms: int
    initial_time_ms: int


@dataclass(frozen=True, slots=True)
class Request:
    request_id: int
    timestamp_ms: int
    cost: int


@dataclass(frozen=True, slots=True)
class Decision:
    request_id: int
    outcome: Outcome
    remaining_tokens: int
    effective_time_ms: int


@dataclass(frozen=True, slots=True)
class BucketState:
    tokens: int
    last_refill_ms: int
    seen_ids: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class OracleRequest:
    config: Config
    requests: tuple[Request, ...]


@dataclass(frozen=True, slots=True)
class OracleResponse:
    final_state: BucketState
    decisions: tuple[Decision, ...]
    allowed_count: int
    denied_count: int
    duplicate_count: int


class OracleResponseDict(TypedDict):
    finalState: dict[str, object]
    decisions: list[dict[str, object]]
    allowedCount: int
    deniedCount: int
    duplicateCount: int


def _validate_config(config: Config) -> None:
    require_safe_uint("config.capacity", config.capacity)
    require_safe_uint("config.initialTokens", config.initial_tokens)
    require_safe_uint("config.refillPerMs", config.refill_per_ms)
    require_safe_uint("config.initialTimeMs", config.initial_time_ms)


def _validate_state(state: BucketState) -> None:
    require_safe_uint("state.tokens", state.tokens)
    require_safe_uint("state.lastRefillMs", state.last_refill_ms)
    for idx, seen_id in enumerate(state.seen_ids):
        require_safe_uint(f"state.seenIds[{idx}]", seen_id)


def _validate_request(request: Request) -> None:
    require_safe_uint("request.requestId", request.request_id)
    require_safe_uint("request.timestampMs", request.timestamp_ms)
    require_safe_uint("request.cost", request.cost)


def init_state(config: Config) -> BucketState:
    _validate_config(config)
    return BucketState(
        tokens=min(config.initial_tokens, config.capacity),
        last_refill_ms=config.initial_time_ms,
        seen_ids=(),
    )


def refill(config: Config, state: BucketState, now_ms: int) -> tuple[int, int]:
    _validate_config(config)
    _validate_state(state)
    require_safe_uint("nowMs", now_ms)

    if now_ms <= state.last_refill_ms:
        return (min(state.tokens, config.capacity), state.last_refill_ms)
    elapsed = now_ms - state.last_refill_ms
    gained = elapsed * config.refill_per_ms
    return (min(config.capacity, state.tokens + gained), now_ms)


def step(config: Config, state: BucketState, request: Request) -> tuple[BucketState, Decision]:
    _validate_config(config)
    _validate_state(state)
    _validate_request(request)

    if request.request_id in state.seen_ids:
        return (
            state,
            Decision(
                request_id=request.request_id,
                outcome="duplicate",
                remaining_tokens=state.tokens,
                effective_time_ms=state.last_refill_ms,
            ),
        )

    avail, effective_time_ms = refill(config, state, request.timestamp_ms)
    if request.cost <= avail:
        remaining = avail - request.cost
        return (
            BucketState(
                tokens=remaining,
                last_refill_ms=effective_time_ms,
                seen_ids=state.seen_ids + (request.request_id,),
            ),
            Decision(
                request_id=request.request_id,
                outcome="allowed",
                remaining_tokens=remaining,
                effective_time_ms=effective_time_ms,
            ),
        )

    return (
        BucketState(
            tokens=avail,
            last_refill_ms=effective_time_ms,
            seen_ids=state.seen_ids,
        ),
        Decision(
            request_id=request.request_id,
            outcome="denied",
            remaining_tokens=avail,
            effective_time_ms=effective_time_ms,
        ),
    )


def evaluate(oracle_req: OracleRequest) -> OracleResponse:
    _validate_config(oracle_req.config)
    for req in oracle_req.requests:
        _validate_request(req)

    state = init_state(oracle_req.config)
    decisions: list[Decision] = []
    allowed_count = 0
    denied_count = 0
    duplicate_count = 0

    for req in oracle_req.requests:
        state, dec = step(oracle_req.config, state, req)
        if dec.outcome == "allowed":
            allowed_count += 1
        elif dec.outcome == "denied":
            denied_count += 1
        else:
            duplicate_count += 1
        decisions.append(dec)

    return OracleResponse(
        final_state=state,
        decisions=tuple(decisions),
        allowed_count=allowed_count,
        denied_count=denied_count,
        duplicate_count=duplicate_count,
    )


def evaluate_json(payload: dict[str, object]) -> OracleResponseDict:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    cfg_raw = check_dict_keys(top["config"], _CONFIG_KEYS, "config")
    reqs_raw = top["requests"]
    if not isinstance(reqs_raw, list):
        raise ValueError("requests must be a list")

    cfg = Config(
        capacity=require_safe_uint("config.capacity", cfg_raw["capacity"]),
        initial_tokens=require_safe_uint("config.initialTokens", cfg_raw["initialTokens"]),
        refill_per_ms=require_safe_uint("config.refillPerMs", cfg_raw["refillPerMs"]),
        initial_time_ms=require_safe_uint("config.initialTimeMs", cfg_raw["initialTimeMs"]),
    )
    reqs: list[Request] = []
    for idx, item in enumerate(reqs_raw):
        item_dict = check_dict_keys(item, _REQUEST_KEYS, f"requests[{idx}]")
        reqs.append(
            Request(
                request_id=require_safe_uint("request.requestId", item_dict["requestId"]),
                timestamp_ms=require_safe_uint("request.timestampMs", item_dict["timestampMs"]),
                cost=require_safe_uint("request.cost", item_dict["cost"]),
            )
        )

    resp = evaluate(OracleRequest(config=cfg, requests=tuple(reqs)))
    return {
        "finalState": {
            "tokens": resp.final_state.tokens,
            "lastRefillMs": resp.final_state.last_refill_ms,
            "seenIds": list(resp.final_state.seen_ids),
        },
        "decisions": [
            {
                "requestId": d.request_id,
                "outcome": d.outcome,
                "remainingTokens": d.remaining_tokens,
                "effectiveTimeMs": d.effective_time_ms,
            }
            for d in resp.decisions
        ],
        "allowedCount": resp.allowed_count,
        "deniedCount": resp.denied_count,
        "duplicateCount": resp.duplicate_count,
    }


def evaluate_wire(raw_json: str) -> OracleResponseDict:
    parsed = loads_strict_unsigned_json(raw_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate_json(parsed)
