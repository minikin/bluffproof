# Spec library

36 specifications of rate limiters, encoders, clocks, consensus steps, CRDTs, caches,
schedulers and access-control checks. Each one has a Lean 4 model with zero-`sorry`
theorems, and Rust, TypeScript and Python implementations that are fuzzed against the
compiled model.

| Measure | Count | Source |
|---|---|---|
| Specs | 36 | `formal/Specs/<Name>.lean`, one per document below |
| Theorems | 330 | `#print axioms` lines across the 36 `*Check.lean` files |
| Worked examples | 139 | `example` declarations, checked by `lake build --wfail` |
| Generated differential cases | 108,000 | 1,000 per spec in each of Rust, TypeScript and Python |
| Shared wire fixtures | 44 | 42 rejections and 2 acceptances in [shared_wire_rejections.json](../tests/fixtures/shared_wire_rejections.json) |

`bluffproof verify` at the repository root reproduces the first three numbers in its header
line.

## Specs

`Slug` is the `spec` value in a [wire request](../docs/reference/wire-protocol.md#requests).
The numbered form, such as `01-token-bucket`, is accepted too.

| # | Spec | Slug | Lean module | Theorems | Examples |
|---|---|---|---|---:|---:|
| 01 | [Idempotent Token Bucket Rate Limiter](01-token-bucket.md) | `token-bucket` | `Specs.TokenBucket` | 15 | 5 |
| 02 | [ITU-T I.371 Leaky Bucket Queue Meter](02-leaky-bucket.md) | `leaky-bucket` | `Specs.LeakyBucket` | 8 | 3 |
| 03 | [Generic Cell Rate Algorithm (GCRA)](03-gcra.md) | `gcra` | `Specs.Gcra` | 8 | 3 |
| 04 | [Integer-Scaled Sliding Window Counter](04-sliding-window.md) | `sliding-window` | `Specs.SlidingWindow` | 8 | 3 |
| 05 | [Circuit Breaker State Machine](05-circuit-breaker.md) | `circuit-breaker` | `Specs.CircuitBreaker` | 11 | 4 |
| 06 | [RFC 5681 AIMD Congestion Window and Exponential Backoff](06-aimd-backoff.md) | `aimd-backoff` | `Specs.AimdBackoff` | 7 | 4 |
| 07 | [RFC 4632 IPv4 CIDR Arithmetic](07-ipv4-cidr.md) | `ipv4-cidr` | `Specs.Ipv4Cidr` | 10 | 4 |
| 08 | [SemVer 2.0.0 Comparator and Caret Matcher](08-semver.md) | `semver` | `Specs.Semver` | 13 | 4 |
| 09 | [DWARF Canonical Unsigned LEB128 Codec](09-leb128.md) | `leb128` | `Specs.Leb128` | 12 | 4 |
| 10 | [RFC 3629 UTF-8 Validator and Codepoint Decoder](10-utf8-validator.md) | `utf8-validator` | `Specs.Utf8Validator` | 11 | 6 |
| 11 | [RFC 6901 JSON Pointer Escape and Lookup](11-json-pointer.md) | `json-pointer` | `Specs.JsonPointer` | 13 | 4 |
| 12 | [RFC 7396 JSON Merge Patch](12-json-merge-patch.md) | `json-merge-patch` | `Specs.JsonMergePatch` | 7 | 2 |
| 13 | [Lamport Logical Clock Simulation](13-lamport-clock.md) | `lamport-clock` | `Specs.LamportClock` | 8 | 3 |
| 14 | [Vector Clock](14-vector-clock.md) | `vector-clock` | `Specs.VectorClock` | 12 | 4 |
| 15 | [Raft Leader Election Vote Safety](15-raft-vote.md) | `raft-vote` | `Specs.RaftVote` | 9 | 4 |
| 16 | [Two-Phase Commit Coordinator](16-two-phase-commit.md) | `two-phase-commit` | `Specs.TwoPhaseCommit` | 9 | 4 |
| 17 | [Fenced Distributed Lease Lock](17-lease-lock.md) | `lease-lock` | `Specs.LeaseLock` | 14 | 4 |
| 18 | [Monotonic 53-Bit Safe Snowflake ID Allocator](18-snowflake-id.md) | `snowflake-id` | `Specs.SnowflakeId` | 10 | 3 |
| 19 | [State-Based Grow-Only Counter CRDT](19-g-counter.md) | `g-counter` | `Specs.GCounter` | 10 | 4 |
| 20 | [State-Based Positive-Negative Counter CRDT](20-pn-counter.md) | `pn-counter` | `Specs.PnCounter` | 6 | 4 |
| 21 | [Last-Writer-Wins Register CRDT](21-lww-register.md) | `lww-register` | `Specs.LwwRegister` | 7 | 4 |
| 22 | [Two-Phase Set CRDT](22-two-phase-set.md) | `two-phase-set` | `Specs.TwoPhaseSet` | 8 | 4 |
| 23 | [Add-Wins Observed-Remove Set CRDT](23-or-set.md) | `or-set` | `Specs.OrSet` | 8 | 3 |
| 24 | [Multi-Value Register CRDT](24-mv-register.md) | `mv-register` | `Specs.MvRegister` | 9 | 3 |
| 25 | [Bounded LRU Cache](25-lru-cache.md) | `lru-cache` | `Specs.LruCache` | 7 | 3 |
| 26 | [Bounded LFU Cache with LRU Tie-Breaking](26-lfu-cache.md) | `lfu-cache` | `Specs.LfuCache` | 6 | 4 |
| 27 | [Nginx Smooth Weighted Round-Robin Scheduler](27-smooth-wrr.md) | `smooth-wrr` | `Specs.SmoothWrr` | 9 | 3 |
| 28 | [Earliest-Deadline-First Task Scheduler](28-edf-scheduler.md) | `edf-scheduler` | `Specs.EdfScheduler` | 6 | 4 |
| 29 | [Consistent Hash Ring Lookup](29-consistent-hash.md) | `consistent-hash` | `Specs.ConsistentHash` | 9 | 5 |
| 30 | [Bounded FIFO Ring Buffer](30-ring-buffer.md) | `ring-buffer` | `Specs.RingBuffer` | 7 | 4 |
| 31 | [ISO/IEC 7812 Luhn Mod-10 Check-Digit Codec](31-luhn-checksum.md) | `luhn-checksum` | `Specs.LuhnChecksum` | 9 | 4 |
| 32 | [RFC 9110 Single Byte-Range Resolver](32-http-byte-range.md) | `http-byte-range` | `Specs.HttpByteRange` | 12 | 6 |
| 33 | [IAM-Style RBAC Policy Evaluator](33-rbac-policy.md) | `rbac-policy` | `Specs.RbacPolicy` | 8 | 4 |
| 34 | [RFC 6238 TOTP Drift Window and Replay Protection](34-totp-window.md) | `totp-window` | `Specs.TotpWindow` | 8 | 5 |
| 35 | [Atomic Double-Entry Ledger](35-double-entry-ledger.md) | `double-entry-ledger` | `Specs.DoubleEntryLedger` | 10 | 3 |
| 36 | [Half-Open Interval Normalizer and Coalescer](36-interval-merge.md) | `interval-merge` | `Specs.IntervalMerge` | 6 | 4 |

Theorem counts include only theorems the axiom audit checks. `private` helper theorems are
proven by the same build but not counted.

## Document format

Every document starts with a title, a `**Status:**` line and a `**Module:**` line listing
the Lean module and the three implementations. The sections are:

- **Context**: the problem and the edge cases that motivate the spec.
- **Wire contract**: each input and output type as JSON. Integers are unsigned and at most
  `9007199254740991`.
- **Rules**: numbered statements such as `**Rule 4 (Replay short-circuit):**`, each backed
  by a theorem, an `example` or a differential test.
- **Acceptance tests**: Given, When, Then scenarios with concrete values.

[Writing a spec](../docs/guides/writing-a-spec.md) walks through a new one from
`bluffproof init` onward.

## Where each spec lives

Spec 31, the Luhn checksum, as an example of the layout every spec here follows:

| Layer | Path |
|---|---|
| Document | [specs/31-luhn-checksum.md](31-luhn-checksum.md) |
| Lean model and theorems | [formal/Specs/LuhnChecksum.lean](../formal/Specs/LuhnChecksum.lean) |
| Axiom audit list | [formal/Specs/LuhnChecksumCheck.lean](../formal/Specs/LuhnChecksumCheck.lean) |
| Oracle dispatch | the `"luhn-checksum" \| "31-luhn-checksum"` arm in [formal/Main.lean](../formal/Main.lean) |
| Rust implementation | [src/specs/luhn_checksum.rs](../src/specs/luhn_checksum.rs) |
| TypeScript implementation | [ts/specs/luhnChecksum.ts](../ts/specs/luhnChecksum.ts) |
| Python implementation | [py/bluffproof_specs/specs/luhn_checksum.py](../py/bluffproof_specs/specs/luhn_checksum.py) |
| Rust generators | [tests/corpus_support/luhn_checksum.rs](../tests/corpus_support/luhn_checksum.rs) |
| TypeScript generators | [tests/corpus_ts_specs/luhnChecksum.ts](../tests/corpus_ts_specs/luhnChecksum.ts) |
| Python generators | [tests/corpus_py_specs/luhn_checksum.py](../tests/corpus_py_specs/luhn_checksum.py) |

Spec 01 predates this layout. Its implementations are
[src/lib.rs](../src/lib.rs), [ts/tokenBucket.ts](../ts/tokenBucket.ts) and
[py/bluffproof_specs/\_\_init\_\_.py](../py/bluffproof_specs/__init__.py), and its suites are
the three `lean_oracle_token_bucket` harnesses in [tests/](../tests).

## Adding a spec to the library

Take the next number, then add each layer and register it:

1. `specs/NN-slug.md`.
2. `formal/Specs/<Name>.lean` and `formal/Specs/<Name>Check.lean`. Import both in
   [formal/Specs.lean](../formal/Specs.lean). Import the module and add a
   `| "slug" | "NN-slug" => Specs.<Name>.evalWireJson inputJson` arm to `dispatchSpec` in
   [formal/Main.lean](../formal/Main.lean).
3. Rust: `src/specs/<snake>.rs` with `pub const SPEC_SLUG` and `pub fn evaluate_wire`,
   declared in [src/specs/mod.rs](../src/specs/mod.rs). Generators in
   `tests/corpus_support/<snake>.rs` with `boundary_inputs`, `invalid_inputs` and
   `gen_input_json`, declared in [tests/corpus_support/mod.rs](../tests/corpus_support/mod.rs).
   One `corpus_spec_suite!` line in [tests/lean_oracle_corpus.rs](../tests/lean_oracle_corpus.rs).
4. TypeScript: `ts/specs/<camel>.ts` exporting `SPEC_SLUG` and `evaluateWire`. Generators in
   `tests/corpus_ts_specs/<camel>.ts` exporting those two plus `boundaryInputs`,
   `invalidInputs` and `inputJsonArb`. Import it and add it to `CORPUS_SPECS` in
   [tests/lean_oracle_corpus.test.ts](../tests/lean_oracle_corpus.test.ts).
5. Python: `py/bluffproof_specs/specs/<snake>.py` with `SPEC_SLUG` and `evaluate_wire`.
   Generators in `tests/corpus_py_specs/<snake>.py` with `BOUNDARY_INPUTS`,
   `INVALID_INPUTS` and `input_json_strategy`. Import it and add it to `CORPUS_MODULES` in
   [tests/test_lean_oracle_corpus.py](../tests/test_lean_oracle_corpus.py).
6. Optional: wire-format edge cases for the new spec in
   [tests/fixtures/shared_wire_rejections.json](../tests/fixtures/shared_wire_rejections.json).

Each suite requires at least four boundary inputs and four invalid inputs per spec. Then
add the row to the table above and run `bluffproof verify --require-suites`.
