# Gherkin reference

A Gherkin feature lists rules, and examples of them as `Given`, `When` and `Then`. `compile` accepts
this subset of Gherkin, in classic `.feature` files and in Cucumber Markdown `.feature.md` files.
Both compile to the same Lean module. The tables below use the classic syntax, and
[Cucumber Markdown](#cucumber-markdown) shows how each construct looks in Markdown.
[Write a spec](../guides/writing-a-spec.md) is the guide.
 Every
error names the file and line, for example
`error: specs/01-rate-limit.feature: line 18: Examples require a Scenario Outline` when
`Examples:` follows a plain `Scenario:`.

| Construct | Meaning |
|---|---|
| `# text` | A comment line, ignored |
| `@slug(<slug>)` | Before `Feature:`, at most once. Sets the slug, the module name and the oracle routes. |
| `@enum(<field>: <a>, <b>)` | Before `Feature:`. Values of `<field>` must be one of the variants, which become a Lean `inductive`. A variant uses letters, digits, `-` and `_`. Every declared field must be bound somewhere. |
| `Feature: <title>` | Required. Lines up to the first keyword are a description. |
| `Background:` | Steps added to every scenario in its scope. One before the first scenario of the feature, and one at the top of each `Rule:`. |
| `Rule: <title>` | A rule to prove. Its theorem stub is `rule_<n>_<title in snake_case>`. Lines up to the first keyword are a description. |
| `Scenario: <title>` | One `example` and one replayed parity case. |
| `Scenario Outline:`, `Scenario Template:` | Expanded once per row of each `Examples:` or `Scenarios:` table. `<column>` placeholders work in the title, steps, table cells and DocStrings. |
| `Given` | Input bindings |
| `When` | Prose, checked only for unknown placeholders |
| `Then` | Output bindings. Every scenario needs at least one. |
| `And`, `But`, `*` | Continue the previous `Given`, `When` or `Then` of the same scenario or background, so none of them can come first |

A step binds values in one of three ways. When a step has a DataTable or a DocString, its
own text is prose.

| Form | Syntax |
|---|---|
| Inline | `key is value` or `key = value`, separated by `,` or ` and ` |
| DataTable | Two columns, key then value. A first row of `field` and `value` is a header. `\|`, `\\` and `\n` escape a pipe, a backslash and a newline. |
| JSON DocString | A JSON object between `"""` or `"""json` and `"""`. Each member is a binding. Nested objects and arrays need this form. |

| Value | Lean type |
|---|---|
| `true`, `false` | `Bool` |
| An integer from `0` to `9007199254740991` | `Nat` |
| `"quoted text"`, with JSON escapes | `String` |
| Any other bare text, such as `standard` | `String`, or the variant of an `@enum` field |
| A JSON object | A generated `structure`, such as `SpecInput_Parcel` for the `parcel` field |
| A JSON array | `List` of its element type |

<!-- pending: Int and Option types -->

`null`, negative numbers, fractions and integers above `9007199254740991` are rejected.
A key starts with a lowercase letter and continues with letters and digits, so `camelCase`
works and `snake_case` does not. Lean keywords such as `match`, `from`, `at` and `end` are
rejected. Every scenario binds the same input keys and the same output keys, with the same
types at every depth. Two scenarios with the same input and different outputs are
rejected, and so is an array that is empty in every scenario, which has no element type.

This feature uses every construct:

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
        | field | value            |
        | label | express, tracked |

      Examples:
        | grams | cents |
        | 1     | 900   |
        | 1001  | 1800  |
```

`SpecInput` gets `country : String`, `parcel : SpecInput_Parcel` and
`speed : SpecInput_Speed_Enum`, and `SpecOutput` gets `cents : Nat` and
`label : String`. The quoted label keeps its comma inside an inline binding, and the table
cell needs no quotes.

## Cucumber Markdown

A `.feature.md` file holds the same constructs in Markdown syntax. Every structural
keyword is a heading, every step is a list item, and a paragraph under `# Feature:` or
`## Rule:` is a description.

| Classic Gherkin | Cucumber Markdown |
|---|---|
| `@slug(<slug>)`, `@enum(<field>: <a>, <b>)` | The tag in inline code on its own line above `# Feature:`, such as `` `@slug(02-shipping-quote)` ``. A bare `@slug(...)` or `@enum(...)` line there works too. |
| `Feature: <title>` | `# Feature: <title>` |
| `Rule: <title>` | `## Rule: <title>` |
| `Background:` | `### Background:` |
| `Scenario: <title>` | `### Scenario: <title>` |
| `Scenario Outline:`, `Scenario Template:` | `### Scenario Outline:`, `### Scenario Template:` |
| `Examples:`, `Scenarios:` | `#### Examples:`, `#### Scenarios:`, followed by a GFM table whose header row is followed by a `\| --- \|` separator row |
| `Given`, `When`, `Then`, `And`, `But`, `*` | A list item that starts with `-`, `*` or `+`, such as `- Given limit is 10`, `- And the parcel` or `- \* tracked` (escape `*` as `\*` when formatting with Prettier) |
| DataTable | A GFM pipe table under the step: `\| field \| value \|`, a `\| --- \| --- \|` row and the bindings, or two-column rows without a separator row (include `\| --- \| --- \|` when using Prettier `--prose-wrap always`) |
| JSON DocString | A fenced code block under the step, opened with ```` ```json ````, ```` ``` ```` or `~~~json` |
| `# text` comment | `<!-- text -->`. A line that starts with `#` is a heading. Close an inline comment on the same line, while standalone `<!-- ... -->` blocks can span lines. |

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
  | field | value            |
  | ----- | ---------------- |
  | label | express, tracked |

#### Examples:

| grams | cents |
| ----- | ----- |
| 1     | 900   |
| 1001  | 1800  |
````
