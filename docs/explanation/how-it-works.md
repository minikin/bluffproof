# How it works

Tests are only as good as the answers they expect. When one author writes the code and its
tests, a wrong assumption lands in both and the tests pass. This is common when a coding agent
writes both from one prompt.

Bluffproof takes the expected answers from somewhere else: a short model in Lean 4. You prove
that the model follows your rules, and a person reviews the rules. Lean compiles the model into
a program, the **oracle**. Your tests then ask the oracle for the right answer to each input.

```mermaid
flowchart TD
  F["Feature: rules and scenarios"] -->|bluffproof compile| L["Lean types and test, generated"]
  L --> M["You write the model and the proofs"]
  M --> S["Forbidden Scan and Spec Discovery"]
  S --> B["Lake Build"]
  B --> K["Kernel Check"]
  K --> A["Axiom Audit"]
  A --> R["Scenario replay on the built oracle"]
  R --> P{"Oracle Parity: same answers?"}
  C["Your code"] --> D["Adapter you write"] --> P
  P -->|yes| OK["PASSED"]
  P -->|no| X["Counterexample"]
```

A hand-written spec follows the same path without `bluffproof compile` and scenario replay.

<a id="forbidden-scan"></a><a id="spec-discovery"></a><a id="lake-build"></a><a id="kernel-check"></a><a id="axiom-audit"></a><a id="meaning-check"></a><a id="lake-configuration"></a><a id="scenario-replay"></a>

## Why there are several Lean checks

`lake build` alone is not enough to trust a proof. Each check closes a gap that the one before
it leaves open:

1. **Forbidden Scan** reads the source. Lean accepts `sorry` with a warning, and a macro or an
   `axiom` can make a false statement look proven. The scan rejects those words. It also
   accepts only a known list of Lake settings, because a setting can swap the compiled code.
   Lean's own parser then refuses every command that could change what later text means.
2. **Spec Discovery** compares the Lean files with the feature: every rule needs a theorem, and
   the generated parts must be unchanged.
3. **Lake Build** compiles everything. Each scenario is an `example` that must hold.
4. **Kernel Check** gives every compiled module of the project to Lean's kernel again, without
   the rest of the compiler.
5. **Axiom Audit** reads the compiled modules as data. It sees what the source scan cannot, such
   as a declaration made by a macro, and it rejects theorems that say nothing about the model.
   It also elaborates each statement again, to find a theorem that means something else than its
   text.

[Verification stages](../reference/stages.md) has the exact rules of each check.

## Why the oracle is replayed

The proofs are about the function `evaluate`. Your tests talk to a compiled program that reads
JSON, picks a spec by name and prints JSON. Those parts have no proofs. For each feature,
`verify` therefore sends every scenario to the built program and compares the answers before
any of your tests run. Reports call this check `Corpus`.

<a id="oracle-parity"></a><a id="which-inputs-are-compared"></a><a id="mistakes-parity-can-miss"></a><a id="failure-evidence"></a>

## How your code is compared

Your test suite starts the oracle, sends it inputs, and calls your code with the same inputs
through a small **adapter** that you write. A suite that exits 0 has not proven that it did any
of this, so `verify` records what the oracle was asked, reads what the test reported, and
asks the oracle for the same inputs again to compare the two itself.

Random inputs rarely hit the one value where `>` and `>=` differ. So `verify` reads the constants
in the model, in the theorems and in your code and has the test try the values on both sides of each. It adds
your scenarios, the failing inputs of earlier runs, and 1,000 generated inputs. When all fields
are booleans, enums or numbers with a small range and there are at most 1,000 combinations, it tries all of them.

[Parity evidence](../reference/evidence.md) has the minimums and the full input rules.

For a `@stateful` feature, one input is a setup and a sequence of commands, and the answer is what
each command returned and what can be seen of the state after it. The project's test then starts no
oracle: `verify` chooses the sequences, asks the oracle, sends each sequence to the test and compares
the answers. [Test a sequence of commands](../guides/stateful.md#5-verify) says which sequences it tries.

## How much the inputs would notice

A pass says that no compared input showed a difference. It does not say whether the inputs could
have shown one. So after a pass `verify` breaks the model on purpose, one small change at a time,
and counts how many of these faults the compared inputs notice. For each one they miss, it names the
change and an input that would catch it. This says something about the tests, not about your code,
so it fails no run unless you set a threshold.
[Strength score](../reference/evidence.md#strength-score) has the details.

The same faults test the rules. When no theorem and no scenario is false for a broken model, the
rules leave its answer open, and `verify` shows
[the answer and the rule](../reference/evidence.md#answers-that-the-rules-leave-open).

## One oracle process per suite

On an Apple Silicon laptop, starting `bluffproof-oracle` for a single `interval-merge` request
takes about 18 ms, while 1,000 requests to one running process take about 30 ms in total. So
the tests in this repository start the oracle once and send one line per input. The
[wire protocol](../reference/wire-protocol.md) guarantees one reply line per request line.

## Proof cache

Checking the same proofs again gives the same answer, so a later `verify` can skip the Lake Build,
the Kernel Check and the Axiom Audit. An entry is found by a key, a hash of the content of the
specs, every file in `formal/` and in its path dependencies, the `[openspec]` settings and the
versions. Of `specs/corpus/`, only the saved inputs in `<slug>.jsonl` are left out. File times do not
count. It is used only when all of this holds:

- The same `bluffproof` program made it, and `lean --version` prints the same version and platform.
- The entry covers every spec in the project, with the same number of theorems and examples.
- A local entry names the hash of every compiled module and of the oracle. Those in `formal/.lake`
  must still have these hashes, so a replaced file does not pass, and the entry is worth as much as
  checking that build output again. It also names the installed toolchain.
- A saved entry, from `--save-proofs`, brings its own modules and oracle. They are unpacked into a
  private directory and hashed there. Nothing in `formal/.lake` is used.

The oracle is hashed before the scenario replay and the suites use it. `--proof-only` without
Gherkin features does not run the oracle and does not hash it.

An entry is written after the four stages and the replay passed, and only if the files stayed the
same meanwhile. A run with `--spec` writes one that counts only for the same selection again, never
for all specs. Suites do not matter for it, because they say nothing about the proofs.
There is no key when a proof input is a symlink, when a Lean file uses `include_str`, or when a
variable such as `LEAN_CC` replaces a part of the toolchain. `LD_PRELOAD`, `LD_AUDIT` and
`DYLD_INSERT_LIBRARIES` put other code into every program, `bluffproof` included, so with one of
them `verify` reads and writes no cache and says so. No variable that starts with `LD_` or `DYLD_`
reaches a tool of the Lean toolchain, which finds its own libraries without them.

### After a change

When the project changed, `verify` runs the stages again, but the kernel does not check every module
again. Its answer about a module depends on that module, on all it imports and on Lean, so a result
is kept under a hash of exactly these: every compiled file of the module and of all modules it
imports, the installed toolchain and the build of `bluffproof`. The hashes are taken from the files in
the build directory in each run. `modulesReused` in the report counts the results that were used.

Strength scores are cached per spec in the same way, keyed by the spec module, its transitive
compiled modules and `.lean` source files, the oracle binary, the toolchain, `bluffproof`, and the
inputs the suites compared. On a strength cache hit, `verify` still confirms any cached missed-fault
witness against the live oracle before accepting the score.

The parts of a compiled `module` must name the same imports, or the Axiom Audit fails before the
kernel check. A run also fails when a compiled module changed, appeared or went away while the
checks ran, with and without the cache.

The Forbidden Scan, the Axiom Audit and its check of what each statement means are never reused for a
part of the project, because an instance, a name or an axiom in one module can change what another one
says. They read every module that the run is about.

The constants of the model, which parity needs to choose its inputs, are kept in the same way, for
the hash of all compiled modules.

### Local parity suite cache

On your computer, `verify` also keeps passing parity suite results in
`$XDG_CACHE_HOME/bluffproof/results` under a per-suite SHA-256 fingerprint. That fingerprint
covers all workspace files (including `docs/`, `README.md`, `CONTRIBUTING.md`, lockfiles, declared
external path dependencies, and symlink target contents), `ParityInputs` and code constants, the
oracle binary hash, the suite configuration and requirements, and suite environment variables such
as `PATH`, `PYTHONPATH`, `NODE_PATH`, `RUSTFLAGS`, `GOFLAGS`, `PROPTEST_CASES`, `PYTEST_ADDOPTS`,
`BLUFFPROOF_PARITY_SEED`, `CARGO_TARGET_DIR`, and `BLUFFPROOF_SPEC`.

Failing, errored, or mismatching suites are never cached, and unresolved symlinks or unhashable
external dependencies disable the cache for that run. On a cache hit, `verify` still runs
`check_cargo_targets`, `check_no_orphan_harnesses`, `check_production_adapters`,
`check_generated_tests_ran`, and `TrustedOracle` validation against the current oracle, and restores
`SuiteObservations`, suite comparisons, and seed tracking. Runs with `--fresh`, `--no-cache`,
`--proof-cache`, `--save-proofs`, `CI` set, or toolchain/oracle/preload overrides always bypass the
parity cache and run fresh differential sampling.

### What the cache is worth

The cache is a convenience, not evidence for others. It is outside the project, private to your user
account, and entries that others own or can write to are ignored. But every program that runs as you
can write a false entry, and a coding agent that is not confined to the project is such a program.
Therefore `verify` ignores it in CI and with `--fresh`. Use `--no-cache` where you doubt it. A
directory for `--proof-cache` is trusted because you name it: fill it from a job that runs no
untrusted code, and mount it read-only.

## Compiled checks

The source check, the Axiom Audit, the search for constants and the
[strength score](../reference/evidence.md#strength-score) are Lean programs that come with Bluffproof. Lean can interpret them, but then it reads thousands of lines again in every run. So
`verify` compiles each of them with the C compiler of the pinned toolchain and keeps the result in
`programs`, next to the proof cache, for later runs and other projects. The first run with a toolchain
does this while Lake builds. It stops the compiler when the build or a check fails.

- The compiler runs in a private directory and gets no variable of yours, so nothing in the project
  and nothing in the environment takes part. Your own Lean files are not compiled this way.
- A program is found by a hash of its text, the compiler flags, the platform and the path, size and
  last change of every file of the toolchain. A toolchain that was changed for a while and then
  restored counts as another one.
- A kept program must be a regular file of yours that nobody else can write to, with the hash that
  was recorded for it. Each run copies it into a private directory first and starts the copy.
- In CI, with `--fresh` and with `--no-cache` nothing is read or kept. Such a run needs each check
  once, and compiling would take longer than it saves, so Lean interprets them. It compiles only the
  program for the strength score, which can start many times.

When compiling fails, for example because macOS has no command line tools or the temporary directory
does not allow programs, `verify` prints one `note:` with the reason, and Lean interprets the same
text. The result is the same. `BLUFFPROOF_COMPILE_CHECKS=0` always interprets. With `1` a run without
the cache compiles the programs for itself, in a private directory.

<a id="what-is-proven-and-what-is-tested"></a>

## What this adds up to

The model is proven to follow the theorems. Your code is tested against the model. Those are two
different kinds of evidence, and [Trust boundary](trust-boundary.md) lists what each one covers.
