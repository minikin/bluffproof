# Gherkin reference

A [Gherkin](https://cucumber.io/docs/gherkin/reference/) feature lists rules, and examples of them as
`Given`, `When` and `Then`. `compile` accepts this subset of Gherkin, in classic `.feature` files and in Cucumber Markdown `.feature.md` files.
Both compile to the same Lean module. The tables below use the classic syntax, and
[Cucumber Markdown](#cucumber-markdown) shows how each construct looks in Markdown.
[Write a spec](../guides/writing-a-spec.md) is the guide.

Every error names the file and line, for example
`error: specs/01-rate-limit.feature: line 18: Examples require a Scenario Outline` when
`Examples:` follows a plain `Scenario:`.

| Construct | Meaning |
|---|---|
| `# text` | A comment line, ignored |
| `@slug(<slug>)` | Before `Feature:`, at most once. Sets the slug, the module name and the oracle routes. |
| `@enum(<field>: <a>, <b>)` | Before `Feature:`. Values of `<field>` must be one of the variants, which become a Lean `inductive`. A variant uses letters, digits, `-` and `_`, and cannot be a name that Lean declares for every type, such as `rec` or `casesOn`. Every declared field must be bound somewhere. |
| `@int(<field>, <field>)` | Before `Feature:`. Makes the fields signed integers. See [Signed integers](#signed-integers). |
| `@optional(<field>, <field>[])` | Before `Feature:`. Lets a field, or the elements of an array, be `null`. See [Optional values](#optional-values). |
| `@range(<field>, <min>..<max>)` | Before `Feature:`. The numbers the field can hold, both ends included. See [Number ranges](#number-ranges). |
| `@stateful` | Before `Feature:`. Scenarios are sequences of commands. See [Sequences of commands](#sequences-of-commands). |
| `Feature: <title>` | Required. Lines up to the first keyword are a description. |
| `Background:` | Steps added to every scenario in its scope. One before the first scenario of the feature, and one at the top of each `Rule:`. |
| `Rule: <title>` | A rule to prove. Its theorem stub is `rule_<n>_<title in snake_case>`. Lines up to the first keyword are a description. |
| `Scenario: <title>` | One `example` and one replayed parity case. |
| `Scenario Outline:`, `Scenario Template:` | Expanded once per row of each `Examples:` or `Scenarios:` table. See [Outlines](#outlines). |
| `Given` | Input bindings |
| `When` | Prose. Text that reads as a value, such as `limit is 5`, is refused because nothing would check it. |
| `Then` | Output bindings. Every scenario needs at least one. |
| `And`, `But`, `*` | Continue the previous `Given`, `When` or `Then` of the same scenario or background, so none of them can come first |

A scenario checks one input against one output, so every `Given` and `When` comes before the
first `Then`. Put a note on a line that starts with `#`: other text inside a scenario or
background is refused, and so are tags such as `@skip` below `Feature:`, keywords in another
case and `# language:` other than `en`.

A step binds values in one of three ways. When a step has a DataTable or a DocString, its
own text is prose and must not hold a value. Only text of the form `x is y` or `x = y` is found
there: a sentence such as `Given the parcel weighs 5 and it is not fragile` above a block with other
values compiles without a word. `compile` and `verify` also do not read the description under a
`Feature:`, a rule or a requirement, so a `SHALL NOT` sentence there is checked only when a
scenario states it.

| Form | Syntax |
|---|---|
| Inline | `key is value` or `key = value`, separated by `,` or ` and ` |
| DataTable | The header `\| field \| value \|`, then one row per field. `\|`, `\\` and `\n` escape a pipe, a backslash and a newline. In a quoted cell only `\|` is an escape of the table, and the others are those of JSON. |
| JSON DocString | A JSON object between `"""` or `"""json` and `"""`. Each member is a binding. Nested objects and arrays need this form. |

| Value | Lean type |
|---|---|
| `true`, `false` | `Bool` |
| An integer from `0` to `9007199254740991` | `Nat` |
| An integer from `-9007199254740991` to `9007199254740991` in an `@int` field | `Int` |
| `null`, or a value of any type in this table, in an `@optional` field | `Option` of the value's type |
| `"quoted text"`, with JSON escapes | `String` |
| One bare word, such as `standard` | `String`, or the variant of an `@enum` field |
| A JSON object | A generated `structure`, such as `SpecInput_Parcel` for the `parcel` field |
| A JSON array | `List` of its element type |

Decimals are rejected, because they are not exact in any of the languages. Use whole minor
units instead, such as `cents is 1999` for 19.99. Exponents such as `1e3`, `-0`, and
integers whose magnitude is above `9007199254740991` are rejected too, and so are a negative
number in a field without `@int` and `null` in a field without `@optional`.

A key starts with a lowercase letter and continues with letters and digits, so `camelCase`
works and `snake_case` does not. Lean keywords such as `match`, `from`, `at` and `end` are
rejected. Rename such a field, for example to `endValue`. Every scenario binds the same input keys and the same output keys, with the same
types at every depth. Two scenarios with the same input and different outputs are
rejected, and so is an array that is empty in every scenario, which has no element type.

There is no map type. Write a map or dictionary as an array of entries, each an object with
the same keys, such as `{"stock": [{"sku": "a1", "count": 3}, {"sku": "b2", "count": 0}]}`.
An array can hold the same key twice and has an order, so say in a rule what a repeated key
means, and sort the entries in the output.

This feature uses every construct except [`@int`](#signed-integers),
[`@optional`](#optional-values), [`@range`](#number-ranges) and
[`@stateful`](#sequences-of-commands):

```gherkin
# Prices follow the 2026 carrier contract.
@slug(02-shipping-quote) @enum(speed: standard, express)
Feature: Shipping quote
  Price a parcel by its started kilograms and its delivery speed.

  Background:
    Given country is "DE"

  Rule: Standard delivery costs 450 cents per started kilogram

    Scenario: A parcel of exactly two kilograms
      Given speed is standard
      And the parcel
        """json
        {"parcel": {"grams": 2000}}
        """
      When the parcel is quoted
      Then cents is 900 and label = "standard, tracked"

  Rule: Express delivery doubles the standard price

    Background:
      Given speed is express

    Scenario Outline: An express parcel of <grams> grams
      Given the parcel
        """
        {"parcel": {"grams": <grams>}}
        """
      When the parcel is quoted
      Then cents is <cents>
      * the label
        | field | value              |
        | label | "express, tracked" |

      Examples:
        | grams | cents |
        | 1     | 900   |
        | 1001  | 1800  |
```

`SpecInput` gets `country : String`, `parcel : SpecInput_Parcel` and
`speed : SpecInput_Speed_Enum`, and `SpecOutput` gets `cents : Nat` and
`label : String`. The quoted label keeps its comma in an inline binding and in a table cell.

## Text without quotes

A value without quotes is `true`, `false`, `null`, an integer, or one word. A word starts with
a letter, continues with letters, digits, `-`, `_` and `.`, and ends with a letter or digit.
Everything else needs double quotes, as in `reason is "over the limit"`, because a person could
read it as something other than text. `compile` stops and names the likely intention:

| Written | Instead |
|---|---|
| `ok is not true`, `ok is True`, `ok is yes` | `ok is false`, `ok is true` |
| `count is >= 5`, `count is at least 5` | One exact value. The condition belongs in the `Rule:`. |
| `count is 1 # one` | The comment on its own line |
| `tags is [1, 2]` | A JSON DocString |
| `weight is 5 kg`, `rate is 10%`, `price is $7` | A number, with the unit in the name: `weightKg is 5` |
| `count is 1_000`, `count is 007` | `count is 1000`, `count is 7` |
| `day is 2026-01-31` | `day is "2026-01-31"` |
| `count is **1**`, `` count is `1` ``, `name is 'bob'` | `count is 1`, `name is "bob"` |
| `note is none`, `note is empty` | `note is null` with `@optional(note)`, `note is ""` |
| `left is limit`, where `limit` is another field | The value itself |

The words `yes`, `no`, `on`, `off`, `none`, `nil`, `undefined`, `missing`, `absent`, `empty`,
`nan`, `inf` and `infinity`, and `true`, `false` and `null` with capital letters, need quotes
unless they are variants of the field's `@enum`. A character that a reader cannot see, such as a zero-width
space or a no-break space, is refused in quotes too. Write it as `\u200b`.

After it compiles, `compile` prints the type of every field in one line per feature. Read it
once: a number that arrived as `String` was not written as a number.

```text
Fields read from the scenarios, input => output:
  RateLimit: cost: Nat, limit: Nat, used: Nat => allowed: Bool, rejected: Bool, remaining: Nat
```

## Outlines

`<column>` placeholders work in the title, steps, table cells and DocStrings of a
`Scenario Outline:`. A column can have any name, and a placeholder without a column is an error.

- Every column must supply a value of a `Given` or `Then` step. To keep a column as a note, put
  it in the title: `Scenario Outline: <case>`. A column that nothing uses is an error, because
  its values would look checked.
- A cell follows the rules for text without quotes where its placeholder stands alone, so write
  `"salt, pepper"` in the cell. Inside quotes, as in `"<name>"`, the cell is plain text.
- In JSON, a placeholder outside quotes needs a cell that is a JSON value.
- A second table needs its own `Examples:` line.

## Signed integers

`@int(delta)` makes every number field called `delta` a Lean `Int`, in inputs and outputs, at
any depth and inside arrays. A negative number never changes a type by itself, because one
new scenario would then change the model and every proof about it. Without the tag, `compile`
stops and names the tag to add.

## Optional values

`@optional(note)` makes every field called `note` an `Option`. The absent value is the bare
word `null`, as in JSON. `"null"` in quotes is a string. The
key itself is always required: a request without it is rejected. `@optional(tags[])` makes
the elements of the array `tags` optional instead of the array, and `@optional(grid[][])` the
elements of its inner arrays. At least one scenario must give the field a value, which
decides its type.

```gherkin
@slug(03-withdrawal) @int(balance, left) @optional(limit, reason)
Feature: Withdrawal

  Rule: An account without a limit can go below zero

    Scenario: No limit
      Given balance is 10, amount is 25 and limit is null
      Then left is -15 and reason is null

  Rule: A withdrawal never passes the limit

    Scenario: Past the limit
      Given balance is 10, amount is 25 and limit is 5
      Then left is 10 and reason is "over the limit"
```

`SpecInput` gets `amount : Nat`, `balance : Int` and `limit : Option Nat`, and `SpecOutput`
gets `left : Int` and `reason : Option String`. The parity tests also try negative numbers,
both signs of each constant in the model, and `null`.

In the adapter, an `@int` input is `Json::Int` in Rust and a `number` or `int` elsewhere. An
absent value is `Json::Null` in Rust, `null` in TypeScript and `None` in Python. A TypeScript
implementation that returns `-0` in a feature with an `@int` field is compared as if it
returned `0`.

## Number ranges

`@range(minutes, 0..525600)` says that every number field called `minutes` holds a number from 0
to 525600, both included. It covers inputs and outputs, at any depth, inside arrays and in
`@optional` fields. Use it when the code takes a `u32` or another type that cannot hold every
number, or when a product of the inputs would pass `9007199254740991`.

```gherkin
@slug(04-timer) @int(offset) @range(minutes, 0..525600) @range(offset, -720..840)
Feature: Timer

  Rule: The seconds are the shifted minutes times 60

    Scenario: One hour, one hour ahead
      Given minutes is 60 and offset is 60
      Then seconds is 7200
```

**Nothing outside a range is compared.** An implementation that is wrong at 525601 passes, so give
a range only where no caller can pass another number. `verify` lists every range in its report,
and [`diff`](cli.md#diff) lists a new or narrower one as a possible weakening. If callers can pass
other numbers, write a rule that says what happens then, and leave the range out.

- Each tag has one field, and each field has at most one range. Both ends are whole numbers
  without separators. A negative end needs `@int` too. `5..5` allows one number.
- `compile` refuses a range without a number, such as `9..0`, one for a field that is not a number
  or not there, and a scenario with a number outside. `verify` refuses a saved failing input
  outside, so it cannot be left out without a trace: widen the range or delete the line.
- In the inputs, the parity tests always try both ends, and never go past them. The oracle answers
  a number outside with an error.
- For an output, the oracle answers with an error when the model returns a number outside, and
  parity fails.
- When all fields are small, the tests compare every combination, up to 1,000. `@range(day, 1..7)`
  counts as 7 values.

The Lean types stay `Nat` and `Int`, and each theorem still has to hold for every number. A range
therefore cannot make a false rule provable. If a rule holds only inside the range, say so in the
rule and give its theorem the condition, as in `(h : input.minutes ≤ 525600)`.

## Sequences of commands

With `@stateful`, a scenario is a setup and a sequence of commands instead of one input and one
output. [Test a sequence of commands](../guides/stateful.md) is the guide.

```gherkin
@slug(04-attempts) @stateful
Feature: Login attempts

  Rule: The account locks when the limit is reached

    Scenario: Two wrong passwords
      Given limit is 2
      When login: correct is false
      Then allowed is false
      And state: locked is false
      When login: correct is false
      Then allowed is false
      And state: locked is true
      When unlock
      Then state: locked is false
```

| Step | Meaning |
|---|---|
| `Given <values>` | The setup. It comes before the first `When`, and a `Background:` holds nothing else. |
| `When <command>: <values>` | One command and its arguments. With a DataTable or a DocString, the values go there: `When login:` |
| `When <command>` | A command without arguments |
| `Then <values>` | What the command before it returned. A command that returns nothing has no such step. |
| `Then state: <values>`, `And state: <values>` | What the state shows after the command. When one command has such a step, every command needs one. |

A command has the same arguments and the same results everywhere, and so does the state. Its name is
written like a key, in `camelCase`, and cannot be `state`. Any other text after `When` is an error,
because it would not run. Two fields with the same name share their `@enum`, `@int`, `@optional`
or `@range` tag, also in different commands.

`compile` generates one Lean structure for the arguments and one for the results of each command, such
as `LoginArgs` and `LoginResult`, and also `Setup` and `Observed`.

## Where Lean arithmetic differs

The model is the reference, so parity fails when the implementation uses its language's own
arithmetic in these places. Decide which result you want, and write it in the model.

| In Lean | Result | Elsewhere |
|---|---|---|
| `a - b` on `Nat` | Stops at `0`: `3 - 5 = 0` | Rust panics or wraps on unsigned types. JavaScript and Python give `-2`. |
| `n / 0`, on `Nat` and `Int` | `0`, and `n % 0 = n` | Rust panics, Python raises, and JavaScript gives `Infinity` or `NaN` |
| `a / b` on `Int` | The remainder `a % b` is never negative: `-7 / 2 = -4` and `-7 / -2 = 4` | See the next table |

`Int` has three divisions:

| Lean | `-7` by `2` | `7` by `-2` | `-7` by `-2` | Same as |
|---|---|---|---|---|
| `a / b` | `-4` | `-3` | `4` | Rust `a.div_euclid(b)` |
| `Int.tdiv a b` | `-3` | `-3` | `3` | Rust `a / b`, JavaScript `Math.trunc(a / b)` |
| `Int.fdiv a b` | `-4` | `-4` | `3` | Python `a // b`, JavaScript `Math.floor(a / b)` |

To subtract below zero, use `Int`: `(input.used : Int) - input.limit`. To treat a zero divisor
as an error, give the output an optional field and return `none`.

An output outside the range of its type is an oracle error, not a number. Keep the model's
sums and products inside `9007199254740991`, for example with a rule that caps them
or a [range](#number-ranges) for the inputs.

## Cucumber Markdown

A `.feature.md` file holds the same constructs in Markdown syntax. Every structural
keyword is a heading, every step is a list item, and a paragraph under `# Feature:` or
`## Rule:` is a description.

| Classic Gherkin | Cucumber Markdown |
|---|---|
| `@slug(<slug>)`, `@enum(<field>: <a>, <b>)`, `@int(<field>)`, `@optional(<field>)`, `@range(<field>, <min>..<max>)`, `@stateful` | The tag in inline code on its own line above `# Feature:`, such as `` `@slug(02-shipping-quote)` ``. A bare tag line there works too. |
| `Feature: <title>` | `# Feature: <title>` |
| `Rule: <title>` | `## Rule: <title>` |
| `Background:` | `### Background:` |
| `Scenario: <title>` | `### Scenario: <title>` |
| `Scenario Outline:`, `Scenario Template:` | `### Scenario Outline:`, `### Scenario Template:` |
| `Examples:`, `Scenarios:` | `#### Examples:`, `#### Scenarios:`, followed by a GFM table whose header row is followed by a `\| --- \|` separator row |
| `Given`, `When`, `Then`, `And`, `But`, `*` | A list item that starts with `-`, `*` or `+`, such as `- Given limit is 10`, `- And the parcel` or `- \* tracked` (escape `*` as `\*` when formatting with Prettier) |
| DataTable | A GFM pipe table under the step: `\| field \| value \|`, a `\| --- \| --- \|` row and the bindings. The separator row is optional (include it when using Prettier `--prose-wrap always`). |
| JSON DocString | A fenced code block under the step, opened with ```` ```json ````, ```` ``` ```` or `~~~json` |
| `# text` comment | `<!-- text -->`. A line that starts with `#` is a heading. Close an inline comment on the same line, while standalone `<!-- ... -->` blocks can span lines. |

A struck-through title, such as `## Rule: ~~Old~~` or `### Requirement: ~~Old~~` in OpenSpec,
stops `compile` with an error: it looks deleted and would still be checked. Delete it with
everything under it, or remove the `~` marks. Struck text inside inline code is left alone.

A `Rule:` or `Scenario:` line without its heading, or a line that starts with `Given`,
`When`, `Then`, `And` or `But` without a list bullet, stops `compile` with an error, so a
rule or scenario never turns into a description by accident. Start a description sentence
with another word. In a `Scenario Outline`, `<col>` placeholders outside JSON code fences
may also be written in inline code such as `` `<grams>` `` so Markdown previewers do not
strip them as HTML tags.

The reader follows CommonMark for the block structure around headings. An indented line
continues the paragraph or list item above it, an HTML comment line closes a paragraph, a
blockquote right after a list ends the list, a bare `##` is an empty heading, a backtick in
the info string means the line does not open a backtick fence, and `\<!--` is text rather
than a comment opener. A section heading that CommonMark places inside a paragraph, a list
item or a blockquote, such as `- ### Scenario: Hidden`, `> ## Rule: Hidden` or an indented
`### Scenario:` under a list item, stops `compile` with
`a Gherkin section heading must be a top-level Markdown heading with ASCII spaces, not inside a paragraph, list item, or blockquote`,
so a scenario cannot drop out of the feature unnoticed. The same error covers a heading
whose `#` run is followed by a no-break space instead of an ASCII space. A keyword heading
with a Unicode space around the keyword, such as a no-break space in
`### Scenario Outline:` or after `### `, fails with
`a Gherkin section heading must use ASCII spaces around its keyword`.

The shipping quote above, as `specs/02-shipping-quote.feature.md`:

````markdown
<!-- Prices follow the 2026 carrier contract. -->
`@slug(02-shipping-quote)`
`@enum(speed: standard, express)`
# Feature: Shipping quote

Price a parcel by its started kilograms and its delivery speed.

### Background:

- Given country is "DE"

## Rule: Standard delivery costs 450 cents per started kilogram

### Scenario: A parcel of exactly two kilograms

- Given speed is standard
- And the parcel
  ```json
  {"parcel": {"grams": 2000}}
  ```
- When the parcel is quoted
- Then cents is 900 and label = "standard, tracked"

## Rule: Express delivery doubles the standard price

### Background:

- Given speed is express

### Scenario Outline: An express parcel of <grams> grams

- Given the parcel
  ```
  {"parcel": {"grams": <grams>}}
  ```
- When the parcel is quoted
- Then cents is <cents>
- And the label
  | field | value              |
  | ----- | ------------------ |
  | label | "express, tracked" |

#### Examples:

| grams | cents |
| ----- | ----- |
| 1     | 900   |
| 1001  | 1800  |
````
