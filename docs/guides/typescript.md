# Test TypeScript code against a hand-written spec

For a Gherkin feature, `bluffproof compile` generates the test and you need none of this: see
[Write a spec](writing-a-spec.md#4-connect-your-code).

This guide checks a TypeScript function against a Lean spec with vitest and fast-check. It
uses the `01-clamp` spec from
[Hand-written specs](handwritten-specs.md): `clamp(value, low,
high)` modelled in `formal/Specs/Clamp.lean`. You need Node, npm or pnpm, and `bluffproof`
on `PATH`. Rust is not involved.

## Set up

From the directory that holds `package.json`:

```bash
bluffproof init --name 01-clamp --lang ts
bluffproof toolchain --local
npm install -D vitest fast-check     # or: pnpm add -D vitest fast-check
```

`init` writes `tests/01_clamp.oracle.test.ts`, a starter test that sends 100 fixed values,
0 to 98 and `Number.MAX_SAFE_INTEGER`, to the oracle in one `spawnSync` call. Add `.elan/` and `formal/.lake/` to `.gitignore`.

| Path | Holds |
|---|---|
| `src/clamp.ts` | Your implementation |
| `specs/01-clamp.md` | The rules and the wire contract |
| `formal/Specs/Clamp.lean` | The Lean model, its `example` checks and theorems |
| `tests/oracle.ts` | The oracle client below |
| `tests/01_clamp.oracle.test.ts` | The property test |

The implementation, in `src/clamp.ts`:

```ts
export function clamp(value: number, low: number, high: number): number {
  return Math.min(Math.max(value, low), high);
}
```

## How the test talks to the oracle

`bluffproof verify` sets `BLUFFPROOF_ORACLE_BIN` before it runs vitest. The variable points
at a shim that records each request and reply and runs `formal/.lake/build/bin/bluffproof-oracle`. The
oracle reads one request per line on stdin and writes one reply per line on stdout:

```text
{"spec":"01-clamp","input":{"value":15,"low":2,"high":10}}   ->   {"result":10}
{"spec":"01-clamp","input":{"value":1,"low":2}}              ->   {"error":"payload: missing required field 'high'"}
```

Numbers must be unsigned integers up to `Number.MAX_SAFE_INTEGER`. The
[wire protocol](../reference/wire-protocol.md) has every rule.

`verify` also sets `BLUFFPROOF_PARITY_REPORT`. The test appends one line per comparison to that
file, with the output of your implementation as `actual`:

```json
{"spec":"01-clamp","input":{"value":15,"low":2,"high":10},"actual":{"result":10}}
```

After the suite ends, `verify` asks the oracle for each reported input again and compares the
answers itself. It needs at least 100 distinct inputs for each hand-written spec.

## A persistent oracle client

Starting the oracle costs more than answering a request, so a test that runs 1,000 cases
should keep one process open. `tests/oracle.ts` does that with `spawn` and `readline`. The
oracle answers in request order, so a queue of pending promises matches replies to
requests. `record` reports a comparison to `verify`.

```ts
import { spawn, type ChildProcessByStdio } from "node:child_process";
import { appendFileSync } from "node:fs";
import { createInterface } from "node:readline";
import type { Readable, Writable } from "node:stream";
import { fileURLToPath } from "node:url";

type Waiter = { resolve: (line: string) => void; reject: (err: Error) => void };
type OracleProcess = ChildProcessByStdio<Writable, Readable, null>;

const REPLY_TIMEOUT_MS = 30_000;

export function oracleBin(): string {
  return (
    process.env.BLUFFPROOF_ORACLE_BIN ??
    fileURLToPath(new URL("../formal/.lake/build/bin/bluffproof-oracle", import.meta.url))
  );
}

export function record(spec: string, input: unknown, actual: unknown): void {
  const path = process.env.BLUFFPROOF_PARITY_REPORT;
  if (path) appendFileSync(path, `${JSON.stringify({ spec, input, actual })}\n`);
}

export class OracleClient {
  private child: OracleProcess | undefined;
  private readonly waiting: Waiter[] = [];

  private start(): OracleProcess {
    if (this.child) return this.child;
    const child = spawn(oracleBin(), [], { stdio: ["pipe", "pipe", "inherit"] });
    createInterface({ input: child.stdout }).on("line", (line) => {
      this.waiting.shift()?.resolve(line);
    });
    const fail = (reason: string) => {
      for (const waiter of this.waiting.splice(0)) waiter.reject(new Error(reason));
    };
    child.on("error", (err) => fail(`oracle failed to start: ${err.message}`));
    child.on("exit", (code) => fail(`oracle exited with code ${code}`));
    this.child = child;
    return child;
  }

  async ask(spec: string, input: unknown): Promise<unknown> {
    const child = this.start();
    const request = JSON.stringify({ spec, input });
    let timer: NodeJS.Timeout | undefined;
    const line = new Promise<string>((resolve, reject) => {
      this.waiting.push({ resolve, reject });
      timer = setTimeout(() => {
        reject(new Error(`no oracle reply within ${REPLY_TIMEOUT_MS} ms for ${request}`));
        child.kill();
      }, REPLY_TIMEOUT_MS);
    });
    child.stdin.write(`${request}\n`);
    const reply = JSON.parse(await line.finally(() => clearTimeout(timer)));
    if (reply.error) throw new Error(`oracle rejected ${JSON.stringify(input)}: ${reply.error}`);
    return reply;
  }

  close(): void {
    this.child?.stdin.end();
  }
}
```

Without `BLUFFPROOF_ORACLE_BIN`, `oracleBin` falls back to the Lake build output, so
`npx vitest run` works on its own once a `bluffproof verify` run has built the oracle.
`bluffproof verify --proof-only` builds it too, without running the suites.

## The property test

Replace `tests/01_clamp.oracle.test.ts`:

```ts
import * as fc from "fast-check";
import { afterAll, expect, test } from "vitest";
import { clamp } from "../src/clamp";
import { OracleClient, record } from "./oracle";

const uint = fc.oneof(fc.nat(20), fc.constant(Number.MAX_SAFE_INTEGER), fc.maxSafeNat());
const clampInput = fc.record({ value: uint, low: uint, high: uint });

const oracle = new OracleClient();
afterAll(() => oracle.close());

test("clamp matches the Lean oracle", async () => {
  await fc.assert(
    fc.asyncProperty(clampInput, async (input) => {
      const expected = await oracle.ask("01-clamp", input);
      const actual = { result: clamp(input.value, input.low, input.high) };
      record("01-clamp", input, actual);
      // The trailing newline keeps vitest's "expected ... to deeply equal" text off the input.
      expect(actual, `counterexample input: ${JSON.stringify(input)}\n`).toEqual(expected);
    }),
    {
      numRuns: 1000,
      // fast-check's own failure summary would add its seed and shrink count to the report
      // as extra Input lines, so rethrow the shrunk case's assertion instead.
      reporter: (run) => {
        if (run.failed) throw run.errorInstance ?? new Error(fc.defaultReportMessage(run));
      },
    },
  );
}, 60_000);

test("the oracle rejects input outside the wire contract", async () => {
  await expect(oracle.ask("01-clamp", { value: 1, low: 2 })).rejects.toThrow(
    "missing required field 'high'",
  );
  await expect(oracle.ask("01-clamp", { value: -1, low: 0, high: 5 })).rejects.toThrow(
    "negative or '-0' integer token is not allowed",
  );
});
```

The suite, 1,000 runs included, takes about 300 ms under `verify`. Under
`"moduleResolution": "NodeNext"`, TypeScript wants the imports spelt `../src/clamp.js` and
`./oracle.js`. vitest resolves either form.

The `60_000` is the time limit of the whole test. vitest's default of 5 seconds can stop a slow
run before the oracle client can say which input had no reply.

Four choices in this test decide what the report can show:

- `expect(actual, message).toEqual(expected)` puts the oracle's reply on the expected side.
  vitest prints it under `- Expected` and your value under `+ Received`, and the report
  reads those as `Expected` and `Actual`.
- The message starts with `counterexample input:`, which the report shows as the `Input`.
  Its trailing `\n` puts vitest's `expected ... to deeply equal ...` text on the next line.
- `reporter` rethrows the assertion of the shrunk case. fast-check's default report adds
  its seed, path and shrink count to the log, and the report would list each of them as
  another `Input` line.
- `uint` mixes small numbers, `Number.MAX_SAFE_INTEGER` and `fc.maxSafeNat()`, which
  covers the whole wire range. Equal bounds, zero and the largest wire value come up
  often, where uniform draws over 2^53 values would almost never produce them.

When a spec's input has structure, build it with `fc.record`, `fc.array` and
`fc.constantFrom`, as
[lru_oracle.test.ts](../../examples/typescript-lru-cache/tests/lru_oracle.test.ts) does
for cache operations.

## Run it

```bash
bluffproof verify --require-suites
```

The output, shortened:

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] TypeScript (275ms, 1000 suite-reported comparisons matched oracle): ./node_modules/.bin/vitest run
  Duration: 1.6s
```

With `clamp` written as `Math.max(Math.min(value, high), low)`, which differs from the
model only when `low` is above `high`, the same command fails with the case fast-check
shrank to:

```text
bluffproof verify FAILED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] TypeScript (246ms): ./node_modules/.bin/vitest run
  Duration: 1.5s

Counterexample (TypeScript suite)
  Input: {"value":9007199254740991,"low":1,"high":0}
  Expected:   "result": 0,
  Actual:   "result": 1,
```

fast-check picks a new seed on every run. To replay a failure, remove `reporter` for one
run, read `seed` and `path` from fast-check's report, and pass them back as
`{ numRuns: 1000, seed, path }`.

## Where the suite runs

Without a config file, `verify` runs `./node_modules/.bin/vitest run` in the project root
when `package.json` is there. pnpm and npm both create that file. Tests that live
elsewhere, or a different command, need a `.bluffproof.toml` beside `formal/`:

```toml
require_suites = true

[suites.web]
command = ["pnpm", "exec", "vitest", "run"]
cwd = "web"
```

`cwd` is relative to the config file. Each `[suites.<name>]` table runs one command, and
any `[suites]` table turns detection off. A monorepo with a TypeScript front end and a
Python or Rust back end lists one table per suite. See
[Configuration file](../reference/config.md).

`bluffproof doctor` checks that each configured command exists before a run.

## Continuous integration

The Action installs Lean and the CLI, not Node packages. Set up Node and install
dependencies first:

```yaml
      - uses: actions/checkout@v4
      - uses: actions/setup-node@v4
        with:
          node-version: "22"
      - run: npm ci
      - uses: minikin/bluffproof@v1
```

For a `web/` package, run `npm ci` there with `working-directory: web` and keep
`.bluffproof.toml` at the root. [GitHub Action](github-action.md) lists the inputs.

## When it goes wrong

- `program ./node_modules/.bin/vitest is missing; run npm ci`. Install dependencies in the
  suite's `cwd`.
- `test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN`. The test skipped, was
  filtered out, or vitest ran in a directory without the test. Check `cwd` and the
  `include` pattern in `vitest.config.ts`.
- `oracle failed to start: spawn ... ENOENT` when running vitest directly. Run
  `bluffproof verify` once to build the oracle.
- `needs at least 100 distinct inputs compared with the oracle, found 0`. The test does not
  call `record`, or it ran without the `BLUFFPROOF_PARITY_REPORT` that `verify` sets.
- `no oracle reply within 30000 ms for {...}`. The model does not finish on that input, or takes
  too long. Run that request against the oracle by hand.
- `oracle rejected {...}`. The generator produced a value the wire contract forbids, such
  as a float or a number above `Number.MAX_SAFE_INTEGER`.

[Troubleshooting](../troubleshooting.md) covers the Lean stages.
