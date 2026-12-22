# Coding agents in a pipeline

A coding agent that can edit the implementation can also edit the spec, the proofs and the tests
it is checked with. This page shows a pipeline that notices, in a container without network.

## What to provide

- `bluffproof`, `git` and the Lean toolchain, installed where the agent cannot write. Set
  `BLUFFPROOF_ELAN_HOME` to the toolchain's elan directory. A `.elan/` in the project can hold a
  `lean` that accepts any proof: `--fresh` does not use it, and a run without `--fresh` warns. `verify` needs no network once the
  toolchain and your test dependencies are installed.
- The full hash of the commit a human approved. Check its signature or review yourself:
  Bluffproof does not know who approved it.
- A clone that holds that commit. The history between it and the branch is not needed.
- A checkout that nothing writes to any more. Stop the agent before the first step.

## The steps

```sh
#!/bin/sh
set -eu
approved=$1   # full commit hash, from a trusted source

# 1. The specs, proofs, oracle tests and build settings are those of the approved commit.
bluffproof check-approved --commit "$approved" --all

# 2. Which packages does the change concern?
plan=$(bluffproof plan --base "$approved" --format json)
packages=$(printf '%s' "$plan" | jq -r '.packages[] | select(.decision != "not_needed") | .path')

# 3. Prove and compare them from clean.
printf '%s\n' "$packages" | while IFS= read -r package; do
  [ -n "$package" ] || continue
  (cd "$package" && bluffproof verify --fresh --require-suites </dev/null)
done
```

[`check-approved`](../reference/cli.md#check-approved) exits 15 when a protected file differs. A
change that is meant to edit a spec stops here: have it reviewed, and pass the new commit as the
approved one.

`Cargo.toml`, `package.json`, lockfiles, `conftest.py` and similar files are protected too, because
they decide which tests run. A change that adds a dependency therefore stops here as well. To give it
a shorter review, look at `changedClasses` in the JSON report:

```sh
bluffproof check-approved --commit "$approved" --all --format json | jq -c .changedClasses
```

`["buildConfig"]` means that the specs, proofs, settings and parity tests are the approved ones and
only build or test configuration differs. The reviewer checks that the parity tests still run, for
example that no `autotests = false`, `[[test]]` entry, `exclude`, plugin or changed `test` script
gets in their way. Then approve that commit. Do not skip the review: with such a change, a passing
`verify` can come from another test.

[`plan`](../reference/cli.md#plan) needs a base that passed `verify` itself. If the approved
commit was not verified, leave out step 2 and verify every package. The files are compared with that
commit itself, so an older checkout is a change like any other. If you test for a decision
in your own code, skip a package only when it is exactly `not_needed`, and stop on `error`.

[`verify --fresh`](../reference/cli.md#building-from-clean) builds the proofs and the oracle in a
new directory. `--require-suites` fails a run that compared nothing.

## Reuse proofs

`--fresh` builds the proofs again for every change to the implementation. A cache directory that the
agent cannot write to avoids that. Fill it in a job that checks out only approved commits, for
example after each merge:

```sh
bluffproof verify --fresh --proof-only --save-proofs /srv/proofs
```

Mount the directory read-only in the container that checks the agent's work, and name it in step 3:

```sh
bluffproof verify --fresh --require-suites --proof-cache /proofs
```

If the specs and proofs are the same, `verify` takes the oracle from there and runs only the scan,
the scenario replay and the suites. Otherwise, or if the entry is damaged, it builds from clean.
`proofCache.used` in the JSON report says which of the two happened, and `proofCached` in the output
of `bluffproof plan --base "$approved" --proof-cache /proofs --format json` predicts it.

- Both sides need the same `bluffproof` program and the same Lean version and platform.
- The files belong to the user who saved them and are private. If the check runs as another user,
  run `chmod -R go+rX` on the directory. It must not be writable for the group or others.
- Never let the job that runs the agent's code write to the directory. Bluffproof cannot tell a
  false entry from a true one.

## Several packages

List the code each package compiles from other directories under
[`inputs`](../reference/config.md#files-outside-the-package). Until then, `plan` asks for a
comparison after every change outside the package.

List a hand-written parity test, and the files it includes, under `[protect] paths`.
`check-approved` prints a note for a package in which it found no parity test. Both lists are in
`.bluffproof.toml`, which is protected itself.

## Build directories

Prepared build files can stand in for the code that was reviewed:

- `formal/.lake` holds compiled proofs and the oracle. `check-approved` names it as not to be
  trusted, and `verify --fresh` does not read it.
- Cargo's `target/`, `node_modules/`, `.venv/` and similar directories have the same problem, and
  Bluffproof cannot rebuild them for you. An agent could leave a prepared test binary or a
  patched test runner there. Start the last step without them: delete them and install again from
  a cache the agent cannot write to, or point `CARGO_TARGET_DIR` and its counterparts at an empty
  directory.

Suites run the agent's implementation, its build scripts and whatever `package.json` or a build
configuration calls. That code can do anything the user running `verify` can, also write false
report lines. Run the check in a container that holds nothing else, and list scripts and imported
configuration files under `[protect] paths`.

The same holds for programs the agent could put on `PATH`, and for files in its home directory
such as `~/.cargo/config.toml`. Use a new container for the check where you can.

## After a failure

A failing comparison saves its input to `specs/corpus/`, and a first build without
`formal/lake-manifest.json` writes that file. Both directories are protected, so the next
`check-approved` reports them. Review and commit them with the next approval, or start from a
clean checkout.
