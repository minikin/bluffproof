# JSON reports

`verify`, `compile`, `doctor`, `agents`, `check-approved` and `plan` print one JSON object with `--format json`. The
object names what failed, where it is and what to do next, so a script or a coding agent
does not have to read logs. The [JSON Schema](report.schema.json) describes the same object.

## Example

`specs/01-shipping.feature.md` says that an order of 2500 ships free. The model charges for it,
and its proof of the rule still holds:

```gherkin
# Feature: Shipping

## Rule: Every order costs at most 7

### Scenario: Large order

* Given total is 2500
* Then fee is 0
```

```lean
def evaluate (input : SpecInput) : SpecOutput :=
  { fee := 7 }
```

`bluffproof verify --proof-only --format json` exits 12 and starts with:

<!-- example: wrong model -->
```json
{
  "schemaVersion": 1,
  "decision": "failed",
  "passed": false,
  "failedStage": "lakeBuild",
  "diagnostics": [
    {
      "code": "BP211",
      "stage": "lakeBuild",
      "message": "scenario \"Large order\" fails in the Lean model: evaluate returns {\"fee\":7} for {\"total\":2500}, but the scenario expects {\"fee\":0}.",
      "scenario": "Large order",
      "spec": { "file": "specs/01-shipping.feature.md", "line": 5 },
      "lean": { "file": "formal/Specs/Shipping.lean", "line": 40 },
      "hint": "Correct `evaluate` in the Lean model.",
      "counterexample": {
        "input": { "total": 2500 },
        "expected": { "fee": 0 },
        "actual": { "fee": 7 }
      }
    }
  ],
  "nextAction": "Correct `evaluate` in the Lean model. Then run `bluffproof verify --proof-only --spec Shipping`.",
  "logPath": "formal/.lake/bluffproof/last-failure.log"
}
```

The `message` also carries what Lean said, left out here.

## Fields of every report

| Field | Type | Meaning |
|---|---|---|
| `schemaVersion` | number | `1`. It changes when a field is removed or changes meaning. New fields and new codes do not change it. |
| `command` | string | The name of the command. `verify` leaves it out. |
| `passed` | bool | Whether the command exits 0. For `verify`, read `decision` instead. `plan` and `prove` leave it out. |
| `failedStage` | string or null | The stage that failed: `config`, `toolchain`, `specDiscovery`, `forbiddenScan`, `lakeBuild`, `kernelCheck`, `axiomAudit`, `bddScenarios`, `oracleParity`, `output`, `stamp`, `compile`, `doctor`, `agents`, `checkApproved`, `plan`, `proofCache` or `strength` |
| `diagnostics` | array | What failed, the likely cause first. Empty when the run passed. |
| `nextAction` | string or null | The fix for the first diagnostic and the command that checks it |
| `logPath` | string or null | The complete log of a failed `verify`, from the project root |

`verify` adds the fields listed under [JSON report](cli.md#json-report). `compile` adds
`created`, `updated`, `removed`, `notes`, `agentFiles`, the number of agent files it wrote, and
`features`, a list of `slug`, `module`, `input` and `output`. The last two map each field to the
type it was read as, such as `Nat`, `List String`, `String or null` or `read|write` for an enum.
`doctor` adds `toolchain` and `checks`, a list of `name` and `status`. `agents` adds
`agentFiles`. [`check-approved`](cli.md#check-approved) and [`plan`](cli.md#plan) list their own
fields and decisions.

[`prove`](#prove) has a report of its own.

Arguments that cannot be parsed print a message on stderr and no JSON, with exit code 2.

## Decision

`verify` sums up the run in `decision`, so that a script does not have to combine other fields.

| `decision` | Exit code | Meaning |
|---|---|---|
| `passed` | 0 | The proofs hold, and the suites compared the implementation with the model and found no difference |
| `failed` | 10 to 13 | The project is wrong or incomplete |
| `not_checked` | 0 | The proofs hold, but the implementation was not compared, or not for every spec |
| `error` | 1 or 2 | `verify` could not judge the project: configuration, features that do not parse, toolchain, or an unexpected error |

`decision` is never `passed` when `comparisons` is 0. A run is `not_checked` when it:

- used `--proof-only`
- found no suite to run
- used `--suite` and left a spec without a comparison
- compared against an oracle from `BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN` that differs
  from the one this run built

`not_checked` exits 0, because the run did all it was asked to do, and checking proofs alone is a
normal step while you write a spec. The exit code alone therefore does not show that the
implementation was tested. To make a run without a suite fail, pass `--require-suites` or set
`require_suites = true`: the exit code is then 13 and `decision` is `failed`. A gate that must
not accept anything less should check that `decision` is `passed`.

`comparisons` counts what the passing suites compared, and each entry of `specs` has its own
count. A module that only supports other specs can have 0 there in a run that passed.

## prove

`bluffproof prove --format json` has `schemaVersion`, `command`, `diagnostics` and `nextAction` as
above. It has no `passed` and no `decision`, because it decides nothing.

| Field | Meaning |
|---|---|
| `verification` | Always `false` |
| `result` | `proved` when every theorem has a proof, `missing` is empty, `proofStages` is `passed` and the model matches every scenario, `incomplete` when not, and `error` when `diagnostics` says why nothing was looked at |
| `written` | The files that got new proofs |
| `proofStages` | What the proof stages of `verify` say about the whole project: `passed`, `failed` with their finding in `diagnostics` and `nextAction`, or `notRun` when something else is to do first |
| `specs` | One entry per spec, with `module` and `file` |
| `specs[].scenarios`, `scenariosCompared` | How many scenarios the feature has, and for how many the model was run |
| `specs[].mismatches` | `scenario`, `input`, `expected` and `actual` of each scenario that the model gets wrong |
| `specs[].rules` | One entry per theorem, see below |
| `specs[].problems` | What keeps Lean from reading the file, and examples that do not build |
| `specs[].missing` | What `verify` asks for besides the proofs, such as a check module |
| `specs[].placeholderModel` | Whether the model is still the one that `compile` wrote |

| Field of a rule | Meaning |
|---|---|
| `theorem`, `line` | The full name and the line in `file` |
| `rule` | The title of the rule in the feature |
| `status` | `proved` before this run, `written` by it, `found` and not written, `false`, `unproved`, `unstated`, `empty` when it says nothing about the model, or `notExamined` when Lean stopped before it |
| `proof` | The proof that `prove` found. With `unproved`, it would take the place of the one in the file. |
| `counterexample` | With `false`: `values` of the variables, where a state of a `@stateful` feature is the commands that lead to it, `input` and what the `model` gives for it, the `part` of the conclusion that is false with its `left` and `right` side, and `confirmedBy`: `kernel` or `evaluation` |
| `reason` | Why there is no proof |
| `conditionsMet` | Whether an input that was tried meets the conditions of the rule. Left out when nothing was tried, the rule has no conditions, or it says that nothing meets them. |
| `search` | What the search for an input covered. Finding none is not evidence. For a proved rule, only that no input tried meets its conditions. |

## Fields of a diagnostic

| Field | Type | Meaning |
|---|---|---|
| `code` | string | One of the [codes](#codes) |
| `stage` | string | As in `failedStage` |
| `message` | string | What went wrong |
| `hint` | string | How to fix it |
| `counterexample` | object | `input`, `expected`, `actual`, and the `suite` and `seed` when known. A value is JSON when the suite printed JSON, otherwise the text it printed. |
| `rule`, `scenario` | string | The title of the rule, requirement or scenario |
| `spec` | object | `file` and `line` in the feature or OpenSpec file |
| `lean` | object | `file` and `line` in the Lean module |
| `file` | object | `file` and `line` of any other file, such as a parity test |

Only `code`, `stage`, `message` and `hint` are always there. Files are relative to the project
root, and `line` is left out when it is not known.

## Codes

The code decides the exit code of the command. When a run has several diagnostics, the first
one counts.

| Code | Exit | Meaning |
|---|---|---|
| `BP001` | 1 | Unexpected error, such as a file that cannot be read or written |
| `BP002` | 1 | A report file could not be written |
| `BP003` | 1 | The project changed while `verify` ran, or the verification stamp could not be written |
| `BP011` | 2 | Invalid configuration, or an unknown `--spec` or `--suite` |
| `BP012` | 2 | Lean, Lake or the pinned toolchain is missing |
| `BP013` | 2 | A report path is a verification input |
| `BP014` | 2 | `doctor` found a suite or an oracle that cannot run |
| `BP015` | 2 | `check-approved` or `plan` could not compare the project with the commit |
| `BP016` | 2 | `--save-proofs` could not save the proofs |
| `BP017` | 2 | There is no Bluffproof project in this directory |
| `BP101` | 2 | A feature or an OpenSpec spec does not parse, or two of them collide |
| `BP102` | 10 | Generated files do not match the features |
| `BP103` | 10 | A model or theorem you wrote no longer fits the feature |
| `BP104` | 10 | Agent files are missing or out of date |
| `BP201` | 11 | A Lean file or a Lake setting could weaken the proofs |
| `BP202` | 11 | Lean reports an error or a warning, or cannot compute a scenario |
| `BP203` | 11 | The theorem of a rule is not proved |
| `BP204` | 11 | A rule has no theorem of its own, or a theorem says nothing |
| `BP205` | 11 | The Lean kernel rejected a module |
| `BP206` | 11 | The Axiom Audit rejected a theorem or a decoder, or could not run |
| `BP207` | 11 | Lean text means something else than it says, for example through an instance, a hidden hypothesis or a name that hides another |
| `BP208` | 11 | Git tracks a file in a build directory of Lake, which could hold another proof |
| `BP209` | 11 | The build directory holds a compiled file that Lean would not have written |
| `BP211` | 12 | The model gives a different result than a scenario |
| `BP212` | 12 | The compiled oracle gives a different result than a scenario |
| `BP301` | 13 | The implementation and the model give different results |
| `BP302` | 13 | A parity suite failed without naming an input |
| `BP303` | 13 | A suite passed without comparing enough inputs with the oracle |
| `BP304` | 13 | The parity suites could not start, or do not cover every spec |
| `BP305` | 13 | The inputs that a suite compares notice fewer faults than `min_percent` asks for |
| `BP306` | 13 | `min_percent` is set, but a spec has no strength score, a part of the model without a fault that was compared, or a limit that no input reached |
| `BP307` | 13 | The model's result for a compared input is too large for the interface to carry |
| `BP401` | 14 | `diff --fail-on-weakening` found something removed, changed or loosened |
| `BP402` | 15 | `check-approved` found a protected file that differs |

## Strength score

`strength` lists the [strength score](evidence.md#strength-score) of each spec that a suite
compared. It is left out when the score is off or the run failed before it.

```json
{
  "moduleName": "Specs.Freight",
  "status": "scored",
  "suites": [{ "suite": "Python", "noticed": 11, "missed": 1 }],
  "candidates": 12,
  "undecided": 0,
  "leftOut": 0,
  "harmless": 0,
  "notRun": 0,
  "untried": 0,
  "faults": [
    {
      "status": "missed",
      "missedBy": ["Python"],
      "change": "`input.grams ≥ 30000` became `input.grams > 30000`",
      "definition": "Specs.Freight.evaluate",
      "file": "formal/Specs/Freight.lean",
      "line": 22,
      "catching": {
        "input": { "grams": 30000 },
        "model": { "fee": 0 },
        "fault": { "fee": 7 }
      }
    }
  ]
}
```

| Field | Meaning |
|---|---|
| `status` | `scored`, `noFaults` when no small fault changes the model, or `unavailable` with the cause in `reason` |
| `suites` | The faults each suite noticed and missed. `noticedEveryRun` counts those that an input of every run notices. It is left out for a hand-written spec, where `verify` does not know which inputs come again. |
| `decidedEveryRun` | How many faults every run decides, whichever inputs it draws. Left out for a hand-written spec. `min_percent` is compared with `noticedEveryRun * 100 / (decidedEveryRun + notRun)` of each suite, without the fraction. |
| `candidates` | How many faults the model has. It is the sum of `noticed` and `missed` of any suite, `undecided`, `harmless` and `untried`. |
| `undecided` | How many faults no tried input tells from the model, or that `verify` could not test. `noticed` and `missed` leave them out. |
| `leftOut` | How many of the undecided faults do not fit the types around them: `doesNotFit`. They are not in the percentage. |
| `harmless` | How many faults change no answer. `verify` knows it only where a suite compares all inputs. |
| `notRun` | How many of the undecided faults `verify` could not test: `rejected`, `notBuilt` and `crashed`. They count as not noticed for `min_percent`. The other undecided faults are not in the percentage. |
| `untestedParts` | The parts of the model that fail a threshold, because nothing tested them. Each has its `reason`, `kind`, `part`, `definition`, `file` and `line`. `noFault`: a fault of the part does not fit or could not be tested, and no other one was compared. `neverTrue`, `neverFalse` and `neverTaken`: a [limit that no input reached](evidence.md#limits-that-no-input-reaches). The `kind` is `condition`, `case`, `value` or `call`. Left out when there are none. |
| `notCovered` | [What the score says nothing about](evidence.md#what-the-score-says-nothing-about), with the same fields. This is information and fails nothing. `notChanged`: a call that `verify` has no fault for. The other reasons are those of a place that no input reached and that may be out of reach. Left out when there is nothing. |
| `minPercent` | The threshold of the project. Only in a run where every spec reaches it. |
| `untried` | How many faults were left out because the model has more than 100. They are not in the percentage. |
| `faults` | The missed and the undecided faults. An undecided one has a `reason` in place of `missedBy` and `catching`. |
| `file`, `line` | Where the changed text stands. Lean keeps no line for a part of a definition, so `verify` looks for the text. `line` is that of the name of the definition when the text is there more than once or is written in another way. |
| `rules` | Whether the rules notice the faults, described below. Left out when the check did not start. |
| `catching.savedInputs` | The file of [saved failing inputs](evidence.md#saved-failing-inputs) to add the input to. Left out for a hand-written spec. |

`rules` says whether the theorems and scenarios
[exclude the faults](evidence.md#answers-that-the-rules-leave-open):

| Field | Meaning |
|---|---|
| `contradicted`, `accepted`, `unclear`, `untried` | How many faults have each result. `accepted` means that the public theorems and the scenarios together allow both answers for the input in question. [The results](evidence.md#answers-that-the-rules-leave-open) say how sure this is. |
| `outOfTime` | How many of the `untried` faults a limit of time left out. Another run may check them. |
| `inputs` | How many inputs the values came from |
| `reason` | Why the rules were not checked. All counts are then 0. |
| `gaps` | One accepted fault for each set of changed fields, the best first. `similar` counts the others that change the same fields. |
| `gaps[].input`, `gaps[].model`, `gaps[].fault` | An input, the answer of the model and that of the faulty model |
| `gaps[].fields` | The top-level fields that differ |
| `gaps[].theorems` | The theorems that say something about a field that differs for this input, and allow both answers. Empty when there is none. All that say something about the input when the search for these does not end. Each has its `line` and the title of its `rule` |
| `unread` | The statements that were not evaluated, or only in part or for some values, with the `line` and the `reason`. A scenario has no `theorem`. |

## Size

A failed `verify`, `compile`, `doctor` or `agents` prints less than 16 KB, in JSON and in the default format. A
report that passed is not shortened. `verify` shortens long
excerpts and values, drops blocks that a log repeats, and lists fewer passing specs. Everything the failed stage
printed is in the file that `logPath` names. The next failed run replaces it. When a failed
command shortens a list, `omitted` holds the number of entries it left out, such as
`{"specs": 30}`.
