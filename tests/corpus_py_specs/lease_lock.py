from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.lease_lock import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"operations":[]}',
    '{"operations":[{"op":"acquire","clientId":1,"nowMs":100,"ttlMs":15},{"op":"renew","clientId":2,"nowMs":105,"ttlMs":10},{"op":"renew","clientId":1,"nowMs":108,"ttlMs":12},{"op":"acquire","clientId":3,"nowMs":119,"ttlMs":5},{"op":"renew","clientId":1,"nowMs":120,"ttlMs":10},{"op":"acquire","clientId":3,"nowMs":120,"ttlMs":7},{"op":"release","clientId":3,"nowMs":123,"ttlMs":0}]}',
    '{"operations":[{"op":"acquire","clientId":0,"nowMs":50,"ttlMs":0},{"op":"acquire","clientId":0,"nowMs":50,"ttlMs":20},{"op":"release","clientId":1,"nowMs":40,"ttlMs":0},{"op":"renew","clientId":0,"nowMs":30,"ttlMs":25},{"op":"release","clientId":0,"nowMs":75,"ttlMs":0}]}',
    '{"operations":[{"op":"acquire","clientId":9007199254740991,"nowMs":9007199254740990,"ttlMs":9007199254740991},{"op":"acquire","clientId":2,"nowMs":9007199254740991,"ttlMs":10}]}',
]

INVALID_INPUTS: list[str] = [
    '{"operations":[],"extra":1}',
    '{"operations":[{"op":"acquire","clientId":1,"nowMs":9007199254740992,"ttlMs":10}]}',
    '{"operations":[{"op":"acquire","clientId":1,"nowMs":-1,"ttlMs":10}]}',
    '{"operations":[{"op":"acquire","clientId":1,"nowMs":10,"ttlMs":1.5}]}',
    '{"operations":[{"op":"acquire","clientId":1,"nowMs":1e1,"ttlMs":-0}]}',
]

_BOUNDARY_UINTS = (0, 1, 2, 10, MAX_SAFE_INT - 1, MAX_SAFE_INT)
_SAFE_UINTS = st.one_of(
    st.sampled_from(_BOUNDARY_UINTS),
    st.integers(min_value=0, max_value=500),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    n_ops = draw(st.integers(min_value=0, max_value=24))
    clock = 0
    operations: list[dict[str, object]] = []
    for _ in range(n_ops):
        op_kind = draw(st.sampled_from(("acquire", "renew", "release")))
        client_id = draw(
            st.one_of(
                st.integers(min_value=0, max_value=4),
                _SAFE_UINTS,
            )
        )
        mode = draw(st.sampled_from(("same", "fwd", "skew", "exact")))
        if mode == "same":
            now_ms = clock
        elif mode == "fwd":
            clock = min(MAX_SAFE_INT, clock + draw(st.integers(min_value=1, max_value=60)))
            now_ms = clock
        elif mode == "skew":
            now_ms = max(0, clock - draw(st.integers(min_value=1, max_value=40)))
        else:
            now_ms = draw(_SAFE_UINTS)
            clock = max(clock, now_ms)

        ttl_mode = draw(st.sampled_from(("zero", "small", "any")))
        if ttl_mode == "zero":
            ttl_ms = 0
        elif ttl_mode == "small":
            ttl_ms = draw(st.integers(min_value=1, max_value=50))
        else:
            ttl_ms = draw(_SAFE_UINTS)

        operations.append(
            {
                "op": op_kind,
                "clientId": client_id,
                "nowMs": now_ms,
                "ttlMs": ttl_ms,
            }
        )
    return json.dumps({"operations": operations}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
