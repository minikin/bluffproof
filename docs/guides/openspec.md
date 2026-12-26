# OpenSpec projects

A project that already keeps its requirements in [OpenSpec](https://github.com/Fission-AI/OpenSpec)
can compile them where they are, without a copy under `specs/`. Each requirement becomes a
rule that needs its own Lean theorem, and each scenario becomes a checked example.

Four complete projects show it:

- [Shipping quote](../../examples/openspec-shipping), in Rust, is the smallest.
- [Shop refunds](../../examples/openspec-refunds), in TypeScript, checks a proposed change before it is
  archived.
- [Subscription billing](../../examples/openspec-subscription), in Python, has rules over a sequence of
  commands.
- [Document permissions](../../examples/openspec-permissions), in Go, denies a suspended account for
  every request.

## 1. List the capabilities

Name each capability by its path under `openspec/specs/`:

```toml
# .bluffproof.toml
[openspec]
capabilities = ["orders", "identity/user-auth"]
```

`capabilities = "all"` selects every one. A listed capability must compile completely. One
that is not listed is not verified, and `compile`, `verify` and `doctor` name it on every run:

```text
  OpenSpec: 2 of 3 capabilities in this run; not verified: billing
```

A capability compiles to the module its path spells: `identity/user-auth` becomes
`formal/Specs/IdentityUserAuth.lean`. Two sources that compile to the same module, OpenSpec
capabilities or features in `specs/`, stop the run.

## 2. Write typed values in the scenarios

OpenSpec accepts any prose after `**WHEN**` and `**THEN**`. Bluffproof needs values it can
check, so write inputs and outputs as `key is value`:

```markdown
### Requirement: Parcels over 30 kg are refused

The system SHALL refuse a parcel that weighs more than 30000 grams.

#### Scenario: One gram too heavy

- **GIVEN** weightGrams is 30001 and zone is domestic
- **WHEN** a quote is requested
- **THEN** accepted is false
- **AND** cents is 0
```

- Inputs go in `**GIVEN**`, outputs in `**THEN**`. `**AND**` and `**BUT**` continue the step
  above. `openspec validate --strict` accepts all of them.
- Instead of `key is value`, a step can take a `| field | value |` table or a `json` code
  fence, indented under the bullet. Under `**WHEN**` these are inputs too.
- `**WHEN**` text without a table or fence is a description. It is an error when it reads as
  a value, such as `weightGrams is 5`, because nothing would check it.
- Declare an enum on its own line in the Purpose or in a requirement's text, before its first
  scenario: `` `@enum(zone: domestic, international)` ``. Put it in a requirement if a later change may
  add a value, because a change cannot edit the Purpose.
- Declare a field that can be negative or absent in the same places, with
  `` `@int(balance)` `` or `` `@optional(note)` ``, each on its own line. The absent value is
  `null`, as in `note is null`. A tag applies to the whole capability.
- Declare the numbers a field can hold in the same places, with `` `@range(minutes, 0..525600)` ``.
  [Nothing outside is compared](../reference/gherkin.md#number-ranges).
- Put free text in double quotes, as in `reason is "over the limit"`. Only a single word can
  stand without them. `ok is not true` or `count is >= 5` stops the run instead of becoming text.

Keys, values and types follow the [Gherkin reference](../reference/gherkin.md),
which also covers decimals, maps and
[where Lean arithmetic differs](../reference/gherkin.md#where-lean-arithmetic-differs) from your
language.

For a [sequence of commands](stateful.md), write `` `@stateful` `` on a line of its own in the Purpose.
Each `**WHEN**` is then one command with its values, and a `**THEN**` step holds its result or the
state after it:

```markdown
#### Scenario: A second client waits

- **GIVEN** ttl is 30
- **WHEN** acquire: client is "a" and now is 0
- **THEN** granted is true
- **AND** state: held is true
- **WHEN** acquire: client is "b" and now is 29
- **THEN** granted is false
- **AND** state: held is true
```

## 3. Compile, prove and verify

Run `bluffproof compile`. The first run also installs the [files for coding agents](agents.md), unless
you pass `--no-agents`. Then write the model, the proofs and the parity adapter as
[for a feature](writing-a-spec.md#3-write-the-model-and-prove-the-rules).
`bluffproof verify --require-suites` checks them.

## Verify a change before it is archived

List a change to apply its deltas on top of the main specs:

```toml
[openspec]
capabilities = ["orders"]
changes = ["add-refunds"]
```

Bluffproof merges `openspec/changes/add-refunds/specs/` in memory with the rules of
`openspec archive`, and stops where `archive` would refuse the delta. Changes apply in the
order listed. A `## REMOVED Requirements` name that the main spec does not have removes nothing,
as in `openspec archive`, and `compile` prints a note with its file and line. `openspec archive add-refunds` then leaves the compiled output unchanged, and
`compile` reminds you to remove the change from the list. A change that is not listed is named
in the `verify` output as not applied.

An agent with the [lifecycle hooks](agents.md) needs your approval to edit a verified spec: the
main spec of a listed capability, or its delta in a listed change. It can write new changes
freely, and it can archive a listed change without a prompt, because that leaves the verified
requirements as they were. The hooks report an archive that does not.

`bluffproof diff` compares listed capabilities by requirement and scenario, with the listed
changes applied. Archiving a change you had listed therefore shows no weakening, while taking
a capability off the list does.

## What is an error

Anything that reads as a requirement or scenario but would not be verified stops the run with
its file and line: a requirement without a scenario, a scenario without inputs or without a
`**THEN**`, a heading at the wrong level or without its colon, a repeated requirement name,
free text inside a scenario, or a heading hidden by an HTML comment or an unclosed code fence.
Text inside a closed code fence in a Purpose or a requirement is ignored, as in OpenSpec.
