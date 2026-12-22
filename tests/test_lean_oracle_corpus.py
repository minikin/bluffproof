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

import bluffproof_specs

sys.path.insert(0, str(Path(__file__).resolve().parent))

from corpus_py_specs import (  # noqa: E402
    aimd_backoff,
    circuit_breaker,
    consistent_hash,
    double_entry_ledger,
    edf_scheduler,
    g_counter,
    gcra,
    http_byte_range,
    interval_merge,
    ipv4_cidr,
    json_merge_patch,
    json_pointer,
    lamport_clock,
    leaky_bucket,
    lease_lock,
    leb128,
    lfu_cache,
    lru_cache,
    luhn_checksum,
    lww_register,
    mv_register,
    or_set,
    pn_counter,
    raft_vote,
    rbac_policy,
    ring_buffer,
    semver,
    sliding_window,
    smooth_wrr,
    snowflake_id,
    totp_window,
    two_phase_commit,
    two_phase_set,
    utf8_validator,
    vector_clock,
)
from strict_json_eq import (  # noqa: E402
    assert_strict_json_equal,
    report_comparison,
    resolve_oracle_bin,
)

CORPUS_MODULES = (
    leaky_bucket,
    gcra,
    sliding_window,
    circuit_breaker,
    aimd_backoff,
    ipv4_cidr,
    semver,
    leb128,
    utf8_validator,
    json_pointer,
    json_merge_patch,
    lamport_clock,
    vector_clock,
    raft_vote,
    two_phase_commit,
    lease_lock,
    snowflake_id,
    g_counter,
    pn_counter,
    lww_register,
    two_phase_set,
    or_set,
    mv_register,
    lru_cache,
    lfu_cache,
    smooth_wrr,
    edf_scheduler,
    consistent_hash,
    ring_buffer,
    luhn_checksum,
    http_byte_range,
    rbac_policy,
    totp_window,
    double_entry_ledger,
    interval_merge,
)

ORACLE_READ_TIMEOUT_SECS = 5.0


class CorpusOracleHandle:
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


@pytest.fixture(scope="module")
def corpus_oracle() -> Iterator[CorpusOracleHandle]:
    oracle_bin = resolve_oracle_bin()
    assert oracle_bin.is_file(), f"Lean oracle binary not found at {oracle_bin}"

    # Inherit stderr so Lean diagnostics surface without deadlocking a full pipe.
    proc = subprocess.Popen(
        [str(oracle_bin)],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=None,
        text=True,
        bufsize=1,
    )
    handle = CorpusOracleHandle(proc)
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


def _query_raw_line(handle: CorpusOracleHandle, raw_line: str) -> dict[str, Any]:
    assert handle.proc.stdin is not None
    encoded = f"{raw_line}\n"
    handle.proc.stdin.write(encoded)
    handle.proc.stdin.flush()

    deadline = time.monotonic() + ORACLE_READ_TIMEOUT_SECS
    remaining = max(0.0, deadline - time.monotonic())
    try:
        ok, payload = handle.lines.get(timeout=remaining)
    except queue.Empty as exc:
        handle.proc.kill()
        handle.proc.wait(timeout=5)
        raise AssertionError(
            f"Lean oracle timed out after {ORACLE_READ_TIMEOUT_SECS}s for line={raw_line}"
        ) from exc

    if not ok:
        raise AssertionError(
            f"Lean oracle stdout ended ({payload}, rc={handle.proc.poll()}) for {raw_line}"
        )
    resp = json.loads(payload)
    assert isinstance(resp, dict), f"Expected JSON object from Lean oracle, got {resp!r}"
    return resp


def _query_spec_raw(handle: CorpusOracleHandle, slug: str, raw_input_json: str) -> dict[str, Any]:
    return _query_raw_line(handle, f'{{"spec":{json.dumps(slug)},"input":{raw_input_json}}}')


def test_rejects_invalid_multiplexer_envelopes(corpus_oracle: CorpusOracleHandle) -> None:
    bad_lines = (
        '{"spec":"nonexistent-spec","input":{}}',
        '{"spec":"leaky-bucket","input":{},"extra":1}',
        '{"spec":123,"input":{}}',
        '{"spec":"leaky-bucket"}',
    )
    for raw in bad_lines:
        reply = _query_raw_line(corpus_oracle, raw)
        assert "error" in reply, f"Expected error for bad envelope {raw}, got {reply!r}"


def test_shared_wire_rejection_and_edge_fixture(corpus_oracle: CorpusOracleHandle) -> None:
    fixture_path = Path(__file__).resolve().parent / "fixtures" / "shared_wire_rejections.json"
    fixture = json.loads(fixture_path.read_text(encoding="utf-8"))
    evaluators = {
        "token-bucket": bluffproof_specs.evaluate_wire,
        **{str(mod.SPEC_SLUG): mod.evaluate_wire for mod in CORPUS_MODULES},
    }

    rejections = fixture["rejections"]
    assert len(rejections) >= 40
    for case in rejections:
        slug = case["spec"]
        raw = case["raw"]
        reason = case["reason"]
        eval_fn = evaluators[slug]
        with pytest.raises(ValueError, match="."):
            eval_fn(raw)
        lean_val = _query_spec_raw(corpus_oracle, slug, raw)
        assert "error" in lean_val, f"[{slug}] Lean accepted shared rejection '{reason}': {lean_val}"

    acceptances = fixture["acceptances"]
    assert len(acceptances) >= 2
    for case in acceptances:
        slug = case["spec"]
        raw = case["raw"]
        reason = case["reason"]
        py_val = evaluators[slug](raw)
        report_comparison(slug, raw, py_val)
        lean_val = _query_spec_raw(corpus_oracle, slug, raw)
        assert "error" not in lean_val, f"[{slug}] Lean rejected shared acceptance '{reason}': {lean_val}"
        assert_strict_json_equal(py_val, lean_val, f"{slug} shared acceptance ({reason})")


@pytest.mark.parametrize("spec_mod", CORPUS_MODULES, ids=lambda m: str(m.SPEC_SLUG))
def test_corpus_boundaries_and_invalid_wires(
    corpus_oracle: CorpusOracleHandle, spec_mod: Any
) -> None:
    slug = str(spec_mod.SPEC_SLUG)
    assert len(spec_mod.BOUNDARY_INPUTS) >= 4
    for raw in spec_mod.BOUNDARY_INPUTS:
        py_val = spec_mod.evaluate_wire(raw)
        report_comparison(slug, raw, py_val)
        lean_val = _query_spec_raw(corpus_oracle, slug, raw)
        assert "error" not in lean_val, f"[{slug}] Lean error on valid boundary {raw}: {lean_val}"
        assert_strict_json_equal(py_val, lean_val, f"{slug} boundary {raw}")

    assert len(spec_mod.INVALID_INPUTS) >= 4
    for raw in spec_mod.INVALID_INPUTS:
        with pytest.raises(ValueError):
            spec_mod.evaluate_wire(raw)
        lean_val = _query_spec_raw(corpus_oracle, slug, raw)
        assert "error" in lean_val, f"[{slug}] Lean accepted invalid input {raw}: {lean_val}"


def _make_property_test(spec_mod: Any) -> Any:
    slug = str(spec_mod.SPEC_SLUG)

    @given(raw_input=spec_mod.input_json_strategy())
    @settings(max_examples=1000, deadline=None)
    def _prop_test(corpus_oracle: CorpusOracleHandle, raw_input: str) -> None:
        py_val = spec_mod.evaluate_wire(raw_input)
        report_comparison(slug, raw_input, py_val)
        lean_val = _query_spec_raw(corpus_oracle, slug, raw_input)
        assert "error" not in lean_val, f"[{slug}] Lean error {lean_val!r} on {raw_input}"
        assert_strict_json_equal(py_val, lean_val, f"{slug} prop {raw_input}")

    _prop_test.__name__ = f"test_prop_1000_{slug.replace('-', '_')}"
    return _prop_test


for _spec_mod in CORPUS_MODULES:
    _fn = _make_property_test(_spec_mod)
    globals()[_fn.__name__] = _fn
