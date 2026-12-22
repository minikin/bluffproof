from __future__ import annotations

import json
import queue
import subprocess
import sys
import threading
import time
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

import bluffproof_specs

sys.path.insert(0, str(Path(__file__).resolve().parent))
from strict_json_eq import (  # noqa: E402
    assert_strict_json_equal,
    report_comparison,
    resolve_oracle_bin,
)

MAX_SAFE_INT = 9_007_199_254_740_991
BOUNDARY_UINTS = (0, 1, 2, 10, MAX_SAFE_INT - 1, MAX_SAFE_INT)
ORACLE_READ_TIMEOUT_SECS = 5.0


class OracleProcessHandle:
    def __init__(self, proc: subprocess.Popen[str]) -> None:
        self.proc = proc
        self.lines: queue.Queue[tuple[bool, str]] = queue.Queue()
        self._reader = threading.Thread(target=self._pump_stdout, daemon=True)
        self._reader.start()

    def _pump_stdout(self) -> None:
        assert self.proc.stdout is not None
        try:
            for line in self.proc.stdout:
                self.lines.put((True, line))
            self.lines.put((False, "EOF"))
        except Exception as exc:  # pragma: no cover - defensive reader bridge
            self.lines.put((False, repr(exc)))


@pytest.fixture(scope="session")
def oracle_proc() -> Iterator[OracleProcessHandle]:
    oracle_bin = resolve_oracle_bin()
    assert oracle_bin.is_file(), f"Lean oracle binary not found at {oracle_bin}"

    # Inherit stderr so unexpected diagnostics surface directly without filling an unread pipe.
    proc = subprocess.Popen(
        [str(oracle_bin)],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=None,
        text=True,
        bufsize=1,
    )
    handle = OracleProcessHandle(proc)
    try:
        yield handle
    finally:
        if proc.stdin is not None and not proc.stdin.closed:
            proc.stdin.close()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=5)
        if proc.stdout is not None and not proc.stdout.closed:
            proc.stdout.close()


def _read_line_with_timeout(handle: OracleProcessHandle, encoded_line: str) -> str:
    deadline = time.monotonic() + ORACLE_READ_TIMEOUT_SECS
    remaining = max(0.0, deadline - time.monotonic())
    try:
        ok, payload = handle.lines.get(timeout=remaining)
    except queue.Empty as exc:
        handle.proc.kill()
        handle.proc.wait(timeout=5)
        raise AssertionError(
            f"Lean oracle timed out after {ORACLE_READ_TIMEOUT_SECS}s for line={encoded_line.strip()}"
        ) from exc

    if not ok:
        returncode = handle.proc.poll()
        raise AssertionError(
            f"Lean oracle stdout ended ({payload}, returncode={returncode}) for line={encoded_line.strip()}"
        )
    return payload


def query_raw_oracle(handle: OracleProcessHandle, raw_line: str) -> dict[str, Any]:
    assert handle.proc.stdin is not None, "Oracle process stdin pipe is missing"

    encoded = f"{raw_line}\n"
    try:
        handle.proc.stdin.write(encoded)
        handle.proc.stdin.flush()
    except OSError as exc:
        returncode = handle.proc.poll()
        raise AssertionError(
            f"Failed writing to Lean oracle (returncode={returncode}): {exc}"
        ) from exc

    line = _read_line_with_timeout(handle, encoded)
    try:
        resp = json.loads(line)
    except json.JSONDecodeError as exc:
        raise AssertionError(
            f"Lean oracle returned invalid JSON: {line!r} for line={encoded.strip()}"
        ) from exc

    if not isinstance(resp, dict):
        raise AssertionError(
            f"Lean oracle returned non-object JSON {type(resp).__name__}: {resp!r}"
        )
    return resp


def query_oracle(handle: OracleProcessHandle, payload: dict[str, Any]) -> dict[str, Any]:
    encoded = json.dumps(payload, separators=(",", ":"))
    # The envelope names the route, so `bluffproof verify` can credit the reply to TokenBucket.
    envelope = json.dumps({"spec": "token-bucket", "input": payload}, separators=(",", ":"))
    resp = query_raw_oracle(handle, envelope)
    if "error" in resp:
        raise AssertionError(
            f"Lean oracle returned error {resp['error']!r} for payload={encoded}"
        )
    return resp


def _assert_matches_oracle(handle: OracleProcessHandle, payload: dict[str, Any]) -> dict[str, Any]:
    py_resp = bluffproof_specs.evaluate_json(payload)
    report_comparison("token-bucket", json.dumps(payload), py_resp)
    oracle_resp = query_oracle(handle, payload)
    assert_strict_json_equal(py_resp, oracle_resp)
    return oracle_resp


safe_uints = st.one_of(
    st.sampled_from(BOUNDARY_UINTS),
    st.integers(min_value=0, max_value=1_000),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def oracle_payloads(draw: st.DrawFn) -> dict[str, Any]:
    capacity = draw(safe_uints)
    force_overfull = draw(st.booleans())
    if force_overfull and capacity < MAX_SAFE_INT:
        initial_tokens = draw(
            st.one_of(
                st.just(capacity + 1),
                st.just(MAX_SAFE_INT),
                st.integers(min_value=capacity + 1, max_value=MAX_SAFE_INT),
            )
        )
    else:
        initial_tokens = draw(safe_uints)

    refill_per_ms = draw(safe_uints)
    initial_time_ms = draw(safe_uints)

    num_requests = draw(st.integers(min_value=0, max_value=24))
    requests: list[dict[str, int]] = []
    ref_time_ms = initial_time_ms

    for _ in range(num_requests):
        request_id = draw(
            st.one_of(
                st.integers(min_value=0, max_value=5),
                safe_uints,
            )
        )

        ts_mode = draw(st.sampled_from(("equal", "backward", "forward_small", "arbitrary")))
        if ts_mode == "equal":
            timestamp_ms = ref_time_ms
        elif ts_mode == "backward" and ref_time_ms > 0:
            timestamp_ms = draw(
                st.one_of(
                    st.just(0),
                    st.just(ref_time_ms - 1),
                    st.integers(min_value=0, max_value=ref_time_ms - 1),
                )
            )
        elif ts_mode == "forward_small" and ref_time_ms < MAX_SAFE_INT:
            max_delta = min(1_000, MAX_SAFE_INT - ref_time_ms)
            timestamp_ms = ref_time_ms + draw(st.integers(min_value=1, max_value=max_delta))
        else:
            timestamp_ms = draw(safe_uints)

        if timestamp_ms > ref_time_ms:
            ref_time_ms = timestamp_ms

        cost_mode = draw(st.sampled_from(("zero", "near_capacity", "arbitrary")))
        if cost_mode == "zero":
            cost = 0
        elif cost_mode == "near_capacity":
            upper = min(MAX_SAFE_INT, capacity + 10)
            cost = draw(st.integers(min_value=0, max_value=upper))
        else:
            cost = draw(safe_uints)

        requests.append(
            {
                "requestId": request_id,
                "timestampMs": timestamp_ms,
                "cost": cost,
            }
        )

    return {
        "config": {
            "capacity": capacity,
            "initialTokens": initial_tokens,
            "refillPerMs": refill_per_ms,
            "initialTimeMs": initial_time_ms,
        },
        "requests": requests,
    }


def test_spec_scenario_1_and_asymmetric_denied_skew(
    oracle_proc: OracleProcessHandle,
) -> None:
    payload = {
        "config": {
            "capacity": 10,
            "initialTokens": 4,
            "refillPerMs": 2,
            "initialTimeMs": 100,
        },
        "requests": [
            {"requestId": 1, "timestampMs": 102, "cost": 6},
            {"requestId": 2, "timestampMs": 102, "cost": 5},
            {"requestId": 1, "timestampMs": 105, "cost": 1},
            {"requestId": 2, "timestampMs": 104, "cost": 5},
        ],
    }
    resp = _assert_matches_oracle(oracle_proc, payload)
    assert resp["allowedCount"] == 2
    assert resp["deniedCount"] == 1
    assert resp["duplicateCount"] == 1

    denied_skew = {
        "config": {
            "capacity": 100,
            "initialTokens": 4,
            "refillPerMs": 2,
            "initialTimeMs": 100,
        },
        "requests": [
            {"requestId": 1, "timestampMs": 103, "cost": 50},
            {"requestId": 2, "timestampMs": 101, "cost": 7},
            {"requestId": 3, "timestampMs": 103, "cost": 99},
        ],
    }
    resp_asym = _assert_matches_oracle(oracle_proc, denied_skew)
    assert resp_asym["allowedCount"] == 1
    assert resp_asym["deniedCount"] == 2
    assert resp_asym["duplicateCount"] == 0


@pytest.mark.parametrize(
    ("config", "expected_tokens"),
    [
        (
            {"capacity": 10, "initialTokens": 4, "refillPerMs": 2, "initialTimeMs": 100},
            4,
        ),
        (
            {"capacity": 5, "initialTokens": 99, "refillPerMs": 3, "initialTimeMs": 50},
            5,
        ),
        (
            {"capacity": 0, "initialTokens": 10, "refillPerMs": 1, "initialTimeMs": 0},
            0,
        ),
    ],
)
def test_empty_requests_boundary(
    oracle_proc: OracleProcessHandle,
    config: dict[str, int],
    expected_tokens: int,
) -> None:
    payload = {"config": config, "requests": []}
    resp = _assert_matches_oracle(oracle_proc, payload)
    assert resp["finalState"] == {
        "tokens": expected_tokens,
        "lastRefillMs": config["initialTimeMs"],
        "seenIds": [],
    }


def test_zero_capacity_and_max_safe_refill(oracle_proc: OracleProcessHandle) -> None:
    payload = {
        "config": {
            "capacity": 0,
            "initialTokens": 5,
            "refillPerMs": 100,
            "initialTimeMs": 10,
        },
        "requests": [
            {"requestId": 1, "timestampMs": 20, "cost": 0},
            {"requestId": 2, "timestampMs": 30, "cost": 1},
            {"requestId": 2, "timestampMs": 40, "cost": 0},
            {"requestId": 1, "timestampMs": 50, "cost": 0},
        ],
    }
    _assert_matches_oracle(oracle_proc, payload)

    max_refill = {
        "config": {
            "capacity": MAX_SAFE_INT,
            "initialTokens": 1,
            "refillPerMs": MAX_SAFE_INT,
            "initialTimeMs": 0,
        },
        "requests": [{"requestId": 1, "timestampMs": MAX_SAFE_INT, "cost": MAX_SAFE_INT}],
    }
    _assert_matches_oracle(oracle_proc, max_refill)


@pytest.mark.parametrize(
    "raw_line",
    [
        '{"config":{"capacity":9007199254740992,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[]}',
        '{"config":{"capacity":9007199254740990.5,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[]}',
        '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":1.0,"initialTimeMs":0},"requests":[]}',
        '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":1e1,"initialTimeMs":0},"requests":[]}',
        '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":-0,"initialTimeMs":0},"requests":[]}',
        '{"config":{"capacity":0,"initialTokens":-1,"refillPerMs":0,"initialTimeMs":0},"requests":[]}',
        '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[{"requestId":"3","timestampMs":0,"cost":0}]}',
        '{"config":{"capacity":10,"initialTokens":true,"refillPerMs":0,"initialTimeMs":0},"requests":[]}',
        '{"extra":1,"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[]}',
        '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0,"extra":1},"requests":[]}',
        '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[{"requestId":1,"timestampMs":0,"cost":0,"extra":1}]}',
    ],
)
def test_wire_contract_rejects_raw_non_canonical_and_unknown_keys(
    oracle_proc: OracleProcessHandle,
    raw_line: str,
) -> None:
    with pytest.raises(ValueError):
        bluffproof_specs.evaluate_wire(raw_line)

    oracle_resp = query_raw_oracle(oracle_proc, raw_line)
    assert "error" in oracle_resp


def test_strict_json_equal_rejects_bool_int_conflation() -> None:
    with pytest.raises(AssertionError, match="type mismatch"):
        assert_strict_json_equal({"flag": True}, {"flag": 1})
    with pytest.raises(AssertionError, match="type mismatch"):
        assert_strict_json_equal([False], [0])


@settings(max_examples=1000, deadline=None)
@given(payload=oracle_payloads())
def test_lean_oracle_matches_python_property(
    oracle_proc: OracleProcessHandle,
    payload: dict[str, Any],
) -> None:
    py_resp = bluffproof_specs.evaluate_json(payload)
    report_comparison("token-bucket", json.dumps(payload), py_resp)
    oracle_resp = query_oracle(oracle_proc, payload)
    assert_strict_json_equal(py_resp, oracle_resp)
