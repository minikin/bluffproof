from __future__ import annotations

import json
import os
import selectors
import subprocess
import time
from pathlib import Path
from typing import Any

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from cidr_acl import MAX_IPV4, evaluate

ROOT_DIR = Path(__file__).resolve().parent.parent
DEFAULT_ORACLE_BIN = ROOT_DIR / "formal" / ".lake" / "build" / "bin" / "bluffproof-oracle"
QUERY_TIMEOUT_SECS = 5.0


class OracleClient:
    def __init__(self, binary: Path) -> None:
        if not binary.exists():
            raise FileNotFoundError(f"Oracle binary not found: {binary}")
        self._proc = subprocess.Popen(
            [str(binary)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=None,
            bufsize=0,
        )
        assert self._proc.stdin is not None
        assert self._proc.stdout is not None
        self._selector = selectors.DefaultSelector()
        self._selector.register(self._proc.stdout.fileno(), selectors.EVENT_READ)
        self._rx_buf = bytearray()

    def _read_line(self, timeout_secs: float) -> str:
        assert self._proc.stdout is not None
        fd = self._proc.stdout.fileno()
        deadline = time.monotonic() + timeout_secs

        while True:
            newline_pos = self._rx_buf.find(b"\n")
            if newline_pos != -1:
                line = bytes(self._rx_buf[:newline_pos])
                del self._rx_buf[: newline_pos + 1]
                return line.decode("utf-8")

            remaining = deadline - time.monotonic()
            if remaining <= 0:
                self._kill_and_reap()
                raise TimeoutError(f"Oracle query timed out after {timeout_secs:.1f}s")

            events = self._selector.select(timeout=remaining)
            if not events:
                continue

            chunk = os.read(fd, 4096)
            if not chunk:
                self._kill_and_reap()
                raise EOFError("Oracle subprocess exited unexpectedly")
            self._rx_buf.extend(chunk)

    def query_raw(self, payload: dict[str, Any]) -> dict[str, Any]:
        assert self._proc.stdin is not None
        line = json.dumps(payload, separators=(",", ":")) + "\n"
        self._proc.stdin.write(line.encode("utf-8"))
        self._proc.stdin.flush()
        raw_reply = self._read_line(QUERY_TIMEOUT_SECS)
        return json.loads(raw_reply)

    def query_spec(self, spec_input: dict[str, Any]) -> dict[str, Any]:
        envelope = {"spec": "cidr-acl", "input": spec_input}
        response = self.query_raw(envelope)
        if "error" in response:
            raise AssertionError(
                f"Oracle returned error for valid input {json.dumps(envelope)}: {response['error']}"
            )
        return response

    def _kill_and_reap(self) -> None:
        if self._proc.poll() is None:
            self._proc.kill()
        self._proc.wait(timeout=5.0)

    def close(self) -> None:
        try:
            self._selector.close()
        finally:
            if self._proc.stdin is not None and not self._proc.stdin.closed:
                self._proc.stdin.close()
            try:
                self._proc.wait(timeout=5.0)
            except subprocess.TimeoutExpired:
                self._kill_and_reap()


@pytest.fixture(scope="session")
def oracle() -> OracleClient:
    env_bin = os.environ.get("BLUFFPROOF_ORACLE_BIN")
    binary = Path(env_bin) if env_bin else DEFAULT_ORACLE_BIN
    client = OracleClient(binary)
    try:
        yield client
    finally:
        client.close()


def assert_exact_json_equal(actual: Any, expected: Any, path: str, request_line: str) -> None:
    """Assert structural JSON equality without Python bool/int conflation."""
    assert type(actual) is type(expected), (
        f"Type mismatch at {path}: got {type(actual).__name__} ({actual!r}), "
        f"expected {type(expected).__name__} ({expected!r}); request={request_line}"
    )
    if isinstance(actual, dict):
        assert set(actual.keys()) == set(expected.keys()), (
            f"Key mismatch at {path}: got {sorted(actual.keys())}, "
            f"expected {sorted(expected.keys())}; request={request_line}"
        )
        for key in expected:
            assert_exact_json_equal(actual[key], expected[key], f"{path}.{key}", request_line)
    elif isinstance(actual, list):
        assert len(actual) == len(expected), (
            f"Length mismatch at {path}: got {len(actual)}, "
            f"expected {len(expected)}; request={request_line}"
        )
        for idx, (a_item, e_item) in enumerate(zip(actual, expected)):
            assert_exact_json_equal(a_item, e_item, f"{path}[{idx}]", request_line)
    else:
        assert actual == expected, (
            f"Value mismatch at {path}: got {actual!r}, expected {expected!r}; request={request_line}"
        )


def report_comparison(payload: dict[str, Any], actual: dict[str, Any]) -> None:
    """Record what the package returned.

    ``bluffproof verify`` compares every row with the oracle itself. The row is written before the
    assertion, so a mismatch is on record whatever the exit status.
    """
    report = os.environ.get("BLUFFPROOF_PARITY_REPORT")
    if report:
        with open(report, "a", encoding="utf-8") as file:
            file.write(json.dumps({"spec": "cidr-acl", "input": payload, "actual": actual}) + "\n")


def _ip_strategy() -> st.SearchStrategy[int]:
    return st.one_of(
        st.just(0),
        st.just(1),
        st.just(MAX_IPV4 - 1),
        st.just(MAX_IPV4),
        st.integers(min_value=0, max_value=MAX_IPV4),
    )


def _prefix_len_strategy() -> st.SearchStrategy[int]:
    return st.one_of(
        st.just(0),
        st.just(32),
        st.integers(min_value=0, max_value=32),
    )


@st.composite
def acl_inputs(draw: st.DrawFn) -> dict[str, Any]:
    anchor_ip = draw(_ip_strategy())
    rule_count = draw(st.integers(min_value=0, max_value=12))
    rules: list[dict[str, Any]] = []

    for _ in range(rule_count):
        use_anchor = draw(st.booleans())
        prefix_len = draw(_prefix_len_strategy())
        if use_anchor:
            noise = draw(st.integers(min_value=0, max_value=0xFFFF))
            addr = (anchor_ip ^ noise) & MAX_IPV4
        else:
            addr = draw(_ip_strategy())
        action = draw(st.sampled_from(["allow", "deny"]))
        rules.append({"addr": addr, "prefixLen": prefix_len, "action": action})

    if rules and draw(st.booleans()):
        chosen = draw(st.sampled_from(rules))
        block = 1 << (32 - chosen["prefixLen"])
        net = chosen["addr"] - (chosen["addr"] % block)
        bcast = net + block - 1
        candidates = [
            chosen["addr"],
            net,
            bcast,
            max(0, net - 1),
            min(MAX_IPV4, bcast + 1),
            anchor_ip,
        ]
        packet_ip = draw(st.sampled_from(candidates))
    else:
        packet_ip = draw(_ip_strategy())

    return {"rules": rules, "packetIp": packet_ip}


@settings(max_examples=1000, deadline=None)
@given(payload=acl_inputs())
def test_differential_acl_parity(oracle: OracleClient, payload: dict[str, Any]) -> None:
    request_line = json.dumps({"spec": "cidr-acl", "input": payload}, separators=(",", ":"))
    expected = oracle.query_spec(payload)
    actual = evaluate(payload)
    report_comparison(payload, actual)
    assert_exact_json_equal(actual, expected, "$", request_line)


def test_boundary_cases(oracle: OracleClient) -> None:
    cases = [
        {"rules": [], "packetIp": 0},
        {"rules": [], "packetIp": MAX_IPV4},
        {
            "rules": [
                {"addr": 167837696, "prefixLen": 16, "action": "allow"},
                {"addr": 167772160, "prefixLen": 24, "action": "deny"},
                {"addr": 167772160, "prefixLen": 8, "action": "allow"},
            ],
            "packetIp": 167772202,
        },
        {
            "rules": [{"addr": 3232235876, "prefixLen": 24, "action": "allow"}],
            "packetIp": 3232235777,
        },
        {
            "rules": [{"addr": 167838211, "prefixLen": 0, "action": "allow"}],
            "packetIp": 0,
        },
        {
            "rules": [{"addr": 167838211, "prefixLen": 0, "action": "deny"}],
            "packetIp": MAX_IPV4,
        },
        {
            "rules": [{"addr": 167772165, "prefixLen": 32, "action": "allow"}],
            "packetIp": 167772165,
        },
        {
            "rules": [{"addr": 167772165, "prefixLen": 32, "action": "allow"}],
            "packetIp": 167772166,
        },
    ]

    for payload in cases:
        request_line = json.dumps({"spec": "cidr-acl", "input": payload}, separators=(",", ":"))
        expected = oracle.query_spec(payload)
        actual = evaluate(payload)
        report_comparison(payload, actual)
        assert_exact_json_equal(actual, expected, "$", request_line)


def test_wire_and_validation_rejections(oracle: OracleClient) -> None:
    invalid_inputs: list[dict[str, Any]] = [
        {"rules": [{"addr": 0, "prefixLen": 33, "action": "allow"}], "packetIp": 0},
        {"rules": [{"addr": MAX_IPV4 + 1, "prefixLen": 24, "action": "allow"}], "packetIp": 0},
        {"rules": [], "packetIp": MAX_IPV4 + 1},
        {"rules": [{"addr": 0, "prefixLen": 24, "action": {"allow": None}}], "packetIp": 0},
        {"rules": [{"addr": 0, "prefixLen": 24, "action": "allow", "extra": 1}], "packetIp": 0},
        {"rules": [], "packetIp": True},
        {"rules": [{"addr": False, "prefixLen": 24, "action": "allow"}], "packetIp": 0},
    ]

    for payload in invalid_inputs:
        resp = oracle.query_raw({"spec": "cidr-acl", "input": payload})
        assert "error" in resp and isinstance(resp["error"], str), (
            f"Expected oracle error for {payload!r}, got {resp!r}"
        )
        with pytest.raises(ValueError):
            evaluate(payload)
