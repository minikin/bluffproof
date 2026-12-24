# Wire protocol

`bluffproof-oracle` is the executable Lake builds from `formal/Main.lean`. Test suites
start it once, write one JSON request per line to its stdin and read one JSON reply per
line from its stdout. The protocol is NDJSON in both directions.

Every request and reply on this page was produced by
`formal/.lake/build/bin/bluffproof-oracle` built from this repository.

A test can also leave the oracle to `verify`, and only answer its inputs: see the
[adapter protocol](adapter-protocol.md).

## Transport

- One request is one line of UTF-8 JSON terminated by `\n`. Leading and trailing ASCII
  whitespace is trimmed before parsing.
- The oracle writes exactly one compact JSON reply per request line, in request order, and
  flushes stdout after each one. A harness can write a line and block on reading one line.
- A bad request produces an `{"error":"<message>"}` reply. The process keeps running, so one
  persistent child serves a whole property-test run.
- The process exits with status 0 when stdin reaches end of file.
- The oracle never writes diagnostics to stdout. The example harnesses send stderr to
  `/dev/null` or leave it unread.

## Locating the binary

| Source | Value |
|---|---|
| `BLUFFPROOF_ORACLE_BIN` | Set by `bluffproof verify` for every suite it runs. Points at a recording shim, not at the binary itself. See [Parity evidence](evidence.md#how-the-evidence-is-collected). |
| `LEAN_ORACLE_BIN` | Legacy alias. `verify` sets it to the same shim. |
| `formal/.lake/build/bin/bluffproof-oracle` | Default build output. A hand-written harness may fall back to it when neither variable is set, as the language guides do, so its tests also run outside `verify`. The parity tests that `compile` generates have no fallback: without `BLUFFPROOF_ORACLE_BIN`, the Rust and TypeScript tests return early and the Python test is skipped. Run them through `bluffproof verify --require-suites`. |

[tests/oracle_bin.ts](../../tests/oracle_bin.ts) and
[tests/strict_json_eq.py](../../tests/strict_json_eq.py) show the resolution order in
TypeScript and Python.

## Requests

A request is an envelope object with exactly two keys:

```json
{"spec":"interval-merge","input":{"intervals":[{"start":5,"stop":9},{"start":1,"stop":3},{"start":2,"stop":6},{"start":7,"stop":7}]}}
```

| Key | Type | Meaning |
|---|---|---|
| `spec` | string | Spec slug. `formal/Main.lean` accepts the short slug (`interval-merge`) and the numbered file stem (`36-interval-merge`). |
| `input` | object | The spec's `SpecInput`, as described in the spec's Wire contract section. |

`spec` dispatches to the module's `evalWireJson` function through the `dispatchSpec` match
in `formal/Main.lean`. Each spec documents its input and output shapes in its own Wire
contract section. [specs/README.md](../../specs/README.md) lists every slug in the spec library.

The `formal/Main.lean` in this repository also routes a bare object with `config` and
`requests` keys, with no envelope, to `Specs.TokenBucket`. This keeps the first token-bucket harness
working. The `Main.lean` that `bluffproof init` writes and the projects under
`examples/` require the envelope.

## Replies

A successful reply is the spec's `SpecOutput` object:

```json
{"droppedCount":1,"inputCount":4,"keptCount":3,"merged":[{"start":1,"stop":9}],"mergedCount":1,"totalCovered":8}
```

Lean's JSON printer emits object keys in lexicographic order and no insignificant
whitespace. Compare replies structurally, not as strings, because your implementation's
serializer may order keys differently.

A rejected request produces a single `error` key:

```json
{"error":"intervals[0]: unknown field 'extra'"}
```

A harness should treat an `error` reply to a generated input as a test failure. The input
generator produced something the spec does not accept, or the implementation and the spec
disagree on validity. For inputs that are meant to be invalid, assert that both the oracle
and the implementation reject them.

## Number encoding

Every numeric field is an unsigned integer in `0 .. 9007199254740991` (2^53 - 1), the range
JavaScript represents exactly. An [`@int`](gherkin.md#signed-integers) field
of a compiled feature is an integer in `-9007199254740991 .. 9007199254740991`. A field with a
[`@range`](gherkin.md#number-ranges) holds only the numbers of its range, and another one gets an
error such as `field 'payload.minutes' is 525601, outside its range 0..525600`. `validateRawNumberTokens` in `formal/Specs/OracleWire.lean`
scans the raw request text before parsing, so these forms never reach the model:

| Request fragment | Reply |
|---|---|
| `"start":1.5` | `{"error":"non-canonical integer number token containing '.'"}` |
| `"start":1e2` | `{"error":"non-canonical integer number token containing 'e'"}` |
| `"start":-0` | `{"error":"negative or '-0' integer token is not allowed"}` |
| a number of more than 64 digits | `{"error":"number token longer than 64 digits"}` |
| `"start":9007199254740992` | `{"error":"field 'intervals[0].start' exceeds MAX_SAFE_INT (9007199254740991)"}` |

Once a compiled feature has an `@int` field, `compile` lets the scanner in `formal/Main.lean`
accept a minus sign. `-0` is still rejected, and a negative number in an unsigned field is
rejected by that field's decoder.

The same scanner rejects unpaired UTF-16 surrogate escapes in strings, for example
`{"error":"unpaired high UTF-16 surrogate escape in JSON string"}`. A valid surrogate pair
such as `\uD83D\uDE00` is accepted.

Requests must be UTF-8. Lean replaces invalid bytes with U+FFFD while it reads a line, so the
oracle cannot tell them from a real U+FFFD and rejects both with an error that starts with
`invalid UTF-8 in request`. To send that character, write the escape `\ufffd`.

## Object encoding

| Rule | Request fragment | Reply |
|---|---|---|
| Only the listed keys | `{"start":1,"stop":3,"extra":0}` | `{"error":"intervals[0]: unknown field 'extra'"}` |
| Every listed key present | `{"start":1}` | `{"error":"intervals[0]: missing required field 'stop'"}` |
| Each key once | `{"start":1,"start":2,"stop":3}` | `{"error":"offset 65: duplicate object key \"start\""}` |
| Structures are objects, not positional arrays | `"intervals":[[1,3]]` | `{"error":"object expected"}` |
| Unit enum variants are strings, not objects | `"events":[{"kind":{"ack":null}}]` (`aimd-backoff`) | `{"error":"events[0].kind: expected JSON string"}` |

An [`@optional`](gherkin.md#optional-values) field holds `null` or a value.
Its key must be present either way.

Keys are `camelCase`. A field listed in a spec's wire contract must be present, and
`checkExactKeys` in each `evalWireJson` rejects any field that is not listed.

## Envelope and line errors

| Request line | Reply |
|---|---|
| `{"spec":"no-such-spec","input":{}}` | `{"error":"unknown spec 'no-such-spec'"}` |
| `{"spec":"interval-merge","input":{},"extra":1}` | `{"error":"envelope: unknown field 'extra'"}` |
| `{"spec":"interval-merge"}` | `{"error":"envelope: missing required field 'input'"}` |
| empty or whitespace-only line | `{"error":"empty request line"}` |
| `not json` | `{"error":"offset 0: expected: null"}` |

## Shared fixtures

[tests/fixtures/shared_wire_rejections.json](../../tests/fixtures/shared_wire_rejections.json)
holds 42 rejections and 2 acceptances that the Rust, TypeScript and Python suites of the spec library
all replay. Each entry has a `spec` slug, a human-readable `reason` and the `raw` input
text:

```json
{
  "spec": "aimd-backoff",
  "reason": "object-form unit enum in AimdEvent.kind",
  "raw": "{\"config\":{\"minCwnd\":2,\"maxCwnd\":12,\"initSsthresh\":7,\"baseBackoffMs\":100,\"maxBackoffMs\":350},\"events\":[{\"kind\":{\"ack\":null}}]}"
}
```

Each suite asserts that its own wire decoder and the oracle both reject every entry under
`rejections` and produce equal output for every entry under `acceptances`.

## Implementations of the rules

| Language | File | Entry points |
|---|---|---|
| Lean | [formal/Specs/OracleWire.lean](../../formal/Specs/OracleWire.lean) | `validateRawNumberTokens`, `checkExactKeys`, `checkSafeNat`, `getObjField`, `getArrElems` |
| Rust | [src/wire.rs](../../src/wire.rs) | `from_json_strict`, `validate_strict_unsigned_json_tokens`, `MAX_SAFE_INT` |
| TypeScript | [ts/wire.ts](../../ts/wire.ts) | `parseStrictUnsignedJson`, `assertExactKeys`, `assertSafeUint` |
| Python | [py/bluffproof_specs/wire.py](../../py/bluffproof_specs/wire.py) | `loads_strict_unsigned_json`, `check_dict_keys`, `require_safe_uint` |

`bluffproof init` writes a copy of `OracleWire.lean` into new projects. A unit test in
`crates/bluffproof/src/verify.rs` keeps that template identical to the copy in `formal/`.

`bluffproof compile` resets `formal/Specs/OracleWire.lean` to the shipped copy in a project
with features. A project with only hand-written specs keeps the copy it started with. To take
a newer one, run `bluffproof init example --no-agents` in an empty directory, copy its
`formal/Specs/OracleWire.lean` over yours and run `bluffproof verify`.
