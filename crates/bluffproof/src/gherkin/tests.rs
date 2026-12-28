use std::path::Path;

use super::compiler;
use super::markdown::{self, MdItem};
use super::markdown_blocks::{
    EXPECTED_MARKDOWN_CLAUSE, HIDDEN_SECTION_HEADING, INVISIBLE_KEYWORD, MARKDOWN_SYNTAX,
    STEP_KEYWORDS, UNICODE_SPACE_HEADING,
};
use super::*;

#[test]
fn feature_stems_distinguish_discovery_from_explicit_inputs() {
    for (path, stem, dialect) in [
        ("specs/01-clamp.feature", "01-clamp", Dialect::Classic),
        ("specs/01-clamp.feature.md", "01-clamp", Dialect::Markdown),
    ] {
        let path = Path::new(path);
        assert_eq!(feature_stem(path), Some((stem, dialect)));
        assert_eq!(dialect_and_stem(path), (Some(stem), dialect));
    }
    for path in [
        "specs/01-token-bucket.md",
        "specs/README.md",
        "specs/.feature",
        "specs/.feature.md",
    ] {
        assert_eq!(feature_stem(Path::new(path)), None, "{path}");
    }
    assert_eq!(
        dialect_and_stem(Path::new("source.markdown")),
        (Some("source"), Dialect::Markdown)
    );
    assert_eq!(
        dialect_and_stem(Path::new("x.feature.markdown")),
        (Some("x"), Dialect::Markdown)
    );
    assert_eq!(
        dialect_and_stem(Path::new("source.txt")),
        (Some("source"), Dialect::Classic)
    );
}

#[test]
fn markdown_accepts_bare_tags_bom_and_section_aliases() {
    let source = "\u{feff}<!--\n---\n-->@slug(01-feature) @enum(mode: safe, fast)\n\
        ###### Feature: Input ####\n\
        <!-- inline -->## Rule: Preserve the input\n\
        ### Scenario Template: use <mode>\n\
        + Given mode is <mode>\n\
        - Then result is <mode>\n\
        # Scenarios:\n\
        | mode |\n\
        | :--: |\n\
        | fast |";
    let feature = parse_feature_with_dialect(None, source, Dialect::Markdown)
        .expect("parse Markdown aliases");
    assert_eq!(feature.slug, "01-feature");
    assert_eq!(feature.scenarios[0].title, "use fast");
    assert_eq!(feature.scenarios[0].input["mode"], "fast");
    assert_eq!(feature.scenarios[0].output["result"], "fast");
    assert!(
        parse_feature(
            None,
            "\u{feff}Feature: Input\nScenario: test\nThen result is 0"
        )
        .is_ok()
    );
}

#[test]
fn markdown_reports_bare_gherkin_and_malformed_headings() {
    for clause in [
        "Feature: Duplicate",
        "Rule: Name",
        "Background:",
        "Scenario: Name",
        "Scenario Outline: Name",
        "Scenario Template: Name",
        "Examples:",
        "Scenarios:",
        "Given value is 1",
        "When evaluated",
        "Then result is 1",
        "And value is 1",
        "But result is 1",
    ] {
        let source = format!("# Feature: Input\n{clause}");
        assert_eq!(
            parse_feature_with_dialect(None, &source, Dialect::Markdown).expect_err(clause),
            error(2, MARKDOWN_SYNTAX)
        );
    }
    for clause in [
        "Feature Input",
        "Rule Missing colon",
        "Background value",
        "Scenario Outline Name",
        "Scenario Template Name",
        "Examples missing punctuation",
        "Scenarios name",
    ] {
        let source = format!("# Feature: Input\n## {clause}");
        assert_eq!(
            parse_feature_with_dialect(None, &source, Dialect::Markdown).expect_err(clause),
            error(2, "Gherkin section headings require a colon")
        );
    }
}

#[test]
fn markdown_reports_invalid_tags_steps_and_attachments_at_source_lines() {
    for (suffix, line, detail) in [
        ("## Feature: Second", 2, "duplicate Feature heading"),
        (
            "`@slug(another)`",
            2,
            "tags must appear before the Feature heading",
        ),
        (
            "@enum(mode: safe)",
            2,
            "tags must appear before the Feature heading",
        ),
        (
            "text <!-- open\n## Rule: hidden",
            2,
            "unterminated HTML comment",
        ),
        (
            "- Given value is 1",
            2,
            "unexpected Gherkin step outside Scenario or Background",
        ),
        (
            "### Background:\n- prose",
            3,
            "expected Given, When, Then, And, or But after list marker",
        ),
        (
            "### Scenario: test\n- \n- Then result is 0",
            3,
            "expected Given, When, Then, And, or But after list marker",
        ),
        (
            "### Scenario: test\n- Then result is 0\n## Notes",
            4,
            EXPECTED_MARKDOWN_CLAUSE,
        ),
        (
            "### Scenario Outline: test\n#### Examples:\n## Notes",
            4,
            EXPECTED_MARKDOWN_CLAUSE,
        ),
        (
            "~~~rust\n### Scenario: hidden\n```\n~~~ trailing",
            2,
            "unterminated code fence",
        ),
        (
            "## Scenario: test\n- Then JSON\n```json\n{}\n~~~",
            4,
            "unterminated code fence",
        ),
        (
            "## Scenario: test\n```json\n{}\n```",
            3,
            "code fence has no step",
        ),
        (
            "## Scenario: test\n- Then JSON\n~~~yaml\n{}\n~~~",
            4,
            "expected a json code fence",
        ),
        (
            "## Scenario: test\n- Then JSON\n```j`son\n{}\n```",
            4,
            "backticks are not allowed in a backtick fence info string",
        ),
        (
            "## Scenario: test\n- Then JSON\n```\n  \n```",
            4,
            "empty JSON code fence",
        ),
        (
            "## Scenario: test\n- Then results\n| result | 0 |\n| --- | --- |",
            5,
            "Markdown DataTable header before separator row must be '| field | value |'",
        ),
    ] {
        let source = format!("# Feature: Input\n{suffix}");
        assert_eq!(
            parse_feature_with_dialect(None, &source, Dialect::Markdown).expect_err(suffix),
            error(line, detail),
            "{suffix}"
        );
    }
}

#[test]
fn markdown_skips_only_the_first_delimiter_row() {
    let source = "# Feature: Input\n## Scenario Outline: <value>\n\
        - Then result is <value>\n\
        ### Examples:\n\
        | value |\n\
        | --- |\n\
        | \"---\" |";
    let feature = parse_feature_with_dialect(None, source, Dialect::Markdown)
        .expect("keep the last row as data");
    assert_eq!(feature.scenarios.len(), 1);
    assert_eq!(feature.scenarios[0].output["result"], "---");
}

#[test]
fn expands_rule_backgrounds_outlines_tables_and_json() {
    let source = r#"
@slug(01-nested) @enum(mode: safe, dry-run)
Feature: Nested request
  A description of the feature

  Background:
    Given flag is true

  Scenario: Top-level scenario
    Given a request
      """json
      {"request":{"items":[],"mode":"safe"}}
      """
    Then count is 0 and note = "safe is good, and useful"

  Rule: Count items
    A rule description

    Scenario Template: Count <amount>
      Given a request
        """
        {"request":{"items":[{"amount":<amount>,"tag":"<tag>"}],"mode":"<mode>"}}
        """
      When counting <amount>
      And checking the tags
      Then results
        | field | value |
        | count | <amount> |
      But note is "<tag>"

      Scenarios:
        | amount | mode    | tag |
        | 7      | dry-run | a\|b |
      Examples:
        | amount | mode | tag |
        | 1 | safe | value |
"#;
    let feature = parse_feature(Some("unused"), source).expect("parse outlines");
    assert_eq!(feature.slug, "01-nested");
    assert_eq!(feature.module, "Nested");
    assert_eq!(feature.rules, ["Count items"]);
    assert_eq!(feature.scenarios.len(), 3);
    assert_eq!(feature.scenarios[1].title, "Count 7");
    assert_eq!(
        feature.scenarios[1].input["request"]["items"][0]["tag"],
        "a|b"
    );
    assert_eq!(feature.scenarios[1].output["count"], 7);
    let KnownWireType::Object { fields, .. } = &feature.input["request"] else {
        panic!("expected an object");
    };
    assert!(matches!(fields["items"], KnownWireType::Array(_)));
    assert!(matches!(fields["mode"], KnownWireType::Enum { .. }));
}

#[test]
fn rejects_invalid_schema_with_source_lines() {
    for (invalid, detail) in [
        ("Given match is 1\n Then ready is true", "reserved"),
        (
            "Given value is 9007199254740992\n Then ready is true",
            "the largest supported magnitude is 9007199254740991",
        ),
        (
            "Given value is -1\n Then ready is true",
            "declare the field with `@int(value)`",
        ),
        (
            "Given value is 1.5\n Then ready is true",
            "use whole minor units, such as cents",
        ),
        (
            "Given value is 2.0\n Then ready is true",
            "without a decimal point or an exponent",
        ),
        (
            "Given value is -0\n Then ready is true",
            "an integer has no negative zero",
        ),
        (
            "Given value is null\n Then ready is true",
            "declare it with `@optional(value)`",
        ),
        (
            "Given data\n \"\"\"\n {\"value\":[[1],[null]]}\n \"\"\"\n Then ready is true",
            "declare it with `@optional(value[][])`",
        ),
        (
            "Given value is 1 and value is 2\n Then ready is true",
            "duplicate binding",
        ),
        ("And value is 1\n Then ready is true", "no preceding"),
        (
            "Given data\n \"\"\"\n {\"value\":42}",
            "unterminated JSON DocString",
        ),
        ("Given data\n | value |\n Then ready is true", "two columns"),
        (
            "Given value is 1\n Then ready is true\n Scenario: next\n Given other is 1\n Then ready is false",
            "mismatched field keys",
        ),
        (
            "Given value is 1\n Then ready is true\n Scenario: next\n Given value is false\n Then ready is false",
            "inconsistent value types",
        ),
    ] {
        let source = format!("Feature: schema\n Scenario: test\n {invalid}");
        let err = parse_feature(None, &source).expect_err(invalid);
        assert!(err.starts_with("line "), "{err}");
        assert!(err.contains(detail), "expected {detail:?} in {err}");
    }
}

fn field_types(fields: &Fields) -> Vec<String> {
    fields
        .iter()
        .map(|(key, ty)| format!("{key}: {}", compiler::type_name(ty)))
        .collect()
}

#[test]
fn tags_make_fields_signed_and_optional_wherever_they_are() {
    let feature = parse_feature(
        None,
        r#"@slug(types) @int(delta, path) @enum(mood: good, bad)
@optional(note, mood, tags[], owner, grid[][])
Feature: Types
  Scenario: Values
    Given delta is 5, note is "null", mood is good
    And the rest is
      """
      {"tags":["a",null],"owner":{"delta":-1,"note":"x"},"grid":[[null,1],[]],"path":[0,-2]}
      """
    Then note is null and delta is -9007199254740991
  Scenario: Absent
    Given delta is -5, note is null, mood is null
    And the rest is
      """
      {"tags":[],"owner":null,"grid":[],"path":[]}
      """
    Then note is "none" and delta is 0
"#,
    )
    .expect("valid feature");
    assert_eq!(
        field_types(&feature.input),
        [
            "delta: Int",
            "grid: (List (List (Option Nat)))",
            "mood: (Option SpecInput_Mood_Enum)",
            "note: (Option String)",
            "owner: (Option SpecInput_Owner)",
            "path: (List Int)",
            "tags: (List (Option String))",
        ]
    );
    assert_eq!(
        field_types(&feature.output),
        ["delta: Int", "note: (Option String)"]
    );
    // Only `null` is the absent value. Quoted text is a string.
    assert_eq!(feature.scenarios[0].input["note"], "null");
    assert_eq!(feature.scenarios[1].output["note"], "none");
    assert_eq!(feature.declared["delta"], "@int");
    assert_eq!(feature.declared["tags[]"], "@optional");
    assert!(!feature.declared.contains_key("tags"));
}

#[test]
fn type_tags_that_cannot_hold_are_refused() {
    for (tags, given, detail) in [
        (
            "@int(value)",
            "value is many",
            "is declared @int, so \"many\" must be an integer",
        ),
        ("@int(value)", "value is 1.5", "use whole minor units"),
        ("@int(value)", "value is -0", "no negative zero"),
        (
            "@int(value)",
            "value is -9007199254740992",
            "the largest supported magnitude",
        ),
        ("@int(value)", "value is null", "`@optional(value)`"),
        (
            "@int(other)",
            "value is 1",
            "@int field \"other\" has no binding",
        ),
        (
            "@int(value, value)",
            "value is 1",
            "duplicate @int field \"value\"",
        ),
        (
            "@int(value) @int(value)",
            "value is 1",
            "duplicate @int field",
        ),
        ("@int()", "value is 1", "expected @int(field)"),
        (
            "@int(value[])",
            "value is 1",
            "write `@int(value)`, not `@int(value[])`",
        ),
        (
            "@int(value) @enum(value: a, b)",
            "value is a",
            "declared both @int and @enum",
        ),
        (
            "@optional(value)",
            "value is null",
            "value: cannot infer the type of an optional value that is null in every scenario",
        ),
        (
            "@optional(other)",
            "value is 1",
            "@optional field \"other\" has no binding",
        ),
        (
            "@optional(value[])",
            "value is 1",
            "@optional field \"value[]\" has no binding",
        ),
        (
            "@optional(value) @optional(value)",
            "value is 1",
            "duplicate @optional field",
        ),
        (
            "@optional(value) @int(value)",
            "value is many",
            "must be an integer",
        ),
    ] {
        let source =
            format!("{tags}\nFeature: Types\n Scenario: One\n Given {given}\n Then ok is true");
        let err = parse_feature(None, &source).expect_err(&source);
        assert!(err.starts_with("line "), "{err}");
        assert!(err.contains(detail), "{tags}: {given}: {err}");
    }
    // A wire rejection has this shape, so an output of this type could pass for one.
    let source =
        "@optional(error)\nFeature: Types\n Scenario: One\n Given a is 1\n Then error is bad";
    let err = parse_feature(None, source).expect_err("reserved output");
    assert!(err.contains("reserved for wire rejections"), "{err}");
}

#[test]
fn markdown_reads_type_tags_only_above_the_feature() {
    let body = "\n# Feature: Types\n\n## Scenario: One\n\n- Given delta is -1\n- Then note is x\n";
    for tags in [
        "`@int(delta)` `@optional(note)`",
        "@int(delta) @optional(note)",
    ] {
        let feature = parse_md(&format!("{tags}\n{body}")).expect(tags);
        assert_eq!(field_types(&feature.input), ["delta: Int"]);
        assert_eq!(field_types(&feature.output), ["note: (Option String)"]);
    }
    for tag in ["`@int(delta)`", "@optional(note)"] {
        let err = parse_md(&body.replace("## Scenario", &format!("{tag}\n\n## Scenario")))
            .expect_err(tag);
        assert!(
            err.contains("tags must appear before the Feature heading"),
            "{err}"
        );
    }
}

#[test]
fn markdown_preserves_comments_in_quotes_and_code() {
    let source = "# Feature: Literals\n\
        <!--\n\
        multi-line block comment\n\
        -->\n\
        ## Rule: Preserve comment markers inside strings and code spans\n\
        Text with `<!-- inline -->`, ``unmatched `<!--` ``, ```foo``` and \"a <!-- quoted --> b\" <!-- stripped -->\n\
        `@scope/pkg` is normalized before lookup.\n\
        ### Scenario: Keep literal comments\n\
        - Given label is \"x <!-- y --> z\" <!-- tail comment -->\n\
        - Then out is \"a\\\"<!--\\\"b\" <!-- stripped -->";
    let feature = parse_feature_with_dialect(Some("01-literals"), source, Dialect::Markdown)
        .expect("preserve literals");
    assert_eq!(feature.scenarios[0].input["label"], "x <!-- y --> z");
    assert_eq!(feature.scenarios[0].output["out"], "a\"<!--\"b");

    let unclosed_inline = "# Feature: Inline\n\
        ### Scenario: First\n\
        - Then out is 1 <!-- unclosed\n\
        ### Scenario: Dropped\n\
        - Then out is 2\n\
        <!-- later comment -->";
    assert_eq!(
        parse_feature_with_dialect(Some("01-inline"), unclosed_inline, Dialect::Markdown)
            .expect_err("reject unclosed inline comment"),
        error(3, "unterminated HTML comment")
    );

    let fence_with_unclosed_comment = "# Feature: FenceComment\n\
        ### Scenario: First\n\
        - Then out\n\
          ```json <!-- open\n\
          {}\n\
          ```\n\
        <!-- end -->";
    assert_eq!(
        parse_feature_with_dialect(
            Some("01-fence-comment"),
            fence_with_unclosed_comment,
            Dialect::Markdown
        )
        .expect_err("reject unclosed inline comment on fence"),
        error(4, "unterminated HTML comment")
    );
}

#[test]
fn markdown_handles_thematic_breaks_and_backtick_placeholders() {
    let valid = "\
# Feature: Outline
```ignore
# Feature: Indented prose ignored
```
    # Feature: Four spaces indented code ignored
    - Given wrong is 1
    <!-- ignored -->
### Scenario Outline: Value `<val>`
- Given count is `<val>`
- When computed
- Then results
  | field | value |
  | --- | --- |
  | doubled | `<out>` |
#### Examples:
  | val | out |
  | --- | --- |
  | 2 | 4 |
---
***
___
## Rule: After separator
### Scenario: Next
- Given count is 3
- When computed
- Then doubled is 6";
    let feature = parse_feature_with_dialect(Some("01-outline"), valid, Dialect::Markdown)
        .expect("parse backtick placeholders and thematic breaks");
    assert_eq!(feature.scenarios.len(), 2);
    assert_eq!(feature.scenarios[0].title, "Value 2");
    assert_eq!(feature.scenarios[0].input["count"], 2);
    assert_eq!(feature.scenarios[0].output["doubled"], 4);

    let classic_backticks = "Feature: Classic\n\
        Scenario Outline: Keep `<val>`\n\
          Given label is \"`<val>`\"\n\
          Then out is \"`<val>`\"\n\
          Examples:\n\
            | val |\n\
            | 2   |";
    let classic = parse_feature(Some("01-classic"), classic_backticks)
        .expect("preserve literal backticks in classic outlines");
    assert_eq!(classic.scenarios[0].input["label"], "`2`");
    assert_eq!(classic.scenarios[0].output["out"], "`2`");
}

#[test]
fn markdown_rejects_invalid_when_clauses_and_tables() {
    let classic_when = "Feature: ClassicWhen\n\
        Scenario: Bad\n\
          When action\n\
            | field | value |\n\
            | x | 1 |\n\
          Then out is 1";
    assert_eq!(
        parse_feature(Some("01-classic-when"), classic_when)
            .expect_err("reject classic When attachment"),
        error(3, "When steps do not take DataTable or JSON attachments")
    );

    for (source, line, detail) in [
        (
            "# Feature: Invalid\n### Scenario: Bad prose\nGivn value is 1\n- Then out is 1",
            3,
            EXPECTED_MARKDOWN_CLAUSE,
        ),
        (
            "# Feature: Invalid\n### Background:\nprose line\n- Given x is 1",
            3,
            EXPECTED_MARKDOWN_CLAUSE,
        ),
        (
            "# Feature: Invalid\n### Scenario Outline: <x>\n- Then out is <x>\n#### Examples:\n| x |\n| 1 |",
            5,
            "Markdown Examples table requires a '| --- |' separator row",
        ),
        (
            "# Feature: Invalid\n### Scenario Outline: <x>\n- Then out is <x>\n#### Examples:\n| x |\n\n| --- |\n| 1 |",
            5,
            "Markdown Examples table requires a '| --- |' separator row",
        ),
        (
            "# Feature: Invalid\n### Scenario Outline: <x>\n- Then out is <x>\n#### Examples:\n| x |\n| --- |\n| 1 |\n---\n| 2 |",
            9,
            "unexpected table row after thematic break, start another Examples: section",
        ),
        (
            "# Feature: Invalid\n## Rule: Unused\n### Background:\n- Given broken\n## Rule: Active\n### Scenario: Ok\n- Then out is 1",
            3,
            "Rule Background requires at least one scenario in the Rule",
        ),
        (
            "# Feature: Invalid\n### Scenario: Bad When\n- When action\n```json\n{}\n```\n- Then out is 1",
            3,
            "When steps do not take DataTable or JSON attachments",
        ),
    ] {
        assert_eq!(
            parse_feature_with_dialect(Some("01-bad"), source, Dialect::Markdown)
                .expect_err(source),
            error(line, detail),
            "{source}"
        );
    }
}

#[test]
fn markdown_preserves_fence_context_and_thematic_break_precedence() {
    let nested_fence = "\
`@slug(01-fence)`
# Feature: Fences
`@slug` sets the route for callers.
`@enum` defines output variants.

- A prose note

```markdown
Nested example:
    ```
    code
    ```
~~~
tilde
~~~
```

~~~markdown
    ~~~
    code
    ~~~
~~~

## Rule: After fences
`@slug` can appear in rule prose too.
* * *

    <!-- ignored after spaced thematic break -->
    Given ignored is 1

- Outer prose bullet

      <!-- ignored 6-space code block inside bullet -->
      Given ignored_bullet is 1

### Scenario: Real
-   Given payload

    ```json
    {\"x\": 1}
    ```
- Then x is 1
";
    let feature = parse_feature_with_dialect(Some("01-fence"), nested_fence, Dialect::Markdown)
        .expect("parse nested fences, spaced breaks, and Prettier 4-space steps");
    assert_eq!(feature.rules, ["After fences"]);
    assert_eq!(feature.scenarios.len(), 1);
    assert_eq!(feature.scenarios[0].input["x"], 1);

    let dedented_list_fence = "\
# Feature: Dedent
- Note
  ```text
  unclosed

### Scenario: Next
- Then out is 1
";
    assert_eq!(
        parse_feature_with_dialect(Some("01-dedent"), dedented_list_fence, Dialect::Markdown)
            .expect_err("reject dedented list-item fence"),
        error(3, "unterminated code fence")
    );

    let misplaced_tag = "# Feature: Tagged\n`@slug(01-other)`\n### Scenario: S\n- Then x is 1\n";
    assert_eq!(
        parse_feature_with_dialect(Some("01-tagged"), misplaced_tag, Dialect::Markdown)
            .expect_err("reject tag call after Feature heading"),
        error(2, "tags must appear before the Feature heading")
    );

    assert_eq!(
        draft_slug(
            Some("01-draft"),
            "<!-- note --> `@slug(01-real)`\n# Feature: Draft\n",
            Dialect::Markdown
        ),
        Some("01-real".into())
    );
    assert_eq!(
        draft_slug(
            Some("01-draft"),
            "```markdown\n`@slug(01-fake)`\n```\n",
            Dialect::Markdown
        ),
        Some("01-draft".into())
    );
}

#[test]
fn markdown_closes_tables_on_blank_lines_and_keeps_adjacent_backticks() {
    let joined_examples = "\
# Feature: SplitExamples
### Scenario Outline: <x>
- Then result is \"<x>\"
#### Examples:
| x |
| --- |
| one |

| x |
| --- |
| two |
";
    assert_eq!(
        parse_feature_with_dialect(Some("01-join"), joined_examples, Dialect::Markdown)
            .expect_err("reject second table separated by blank line"),
        error(
            9,
            "unexpected table row after blank line, start another Examples: section"
        )
    );

    let blank_before_row = "\
# Feature: GapExamples
### Scenario Outline: <x>
- Then result is <x>
#### Examples:
| x |
| --- |

| 1 |
";
    assert_eq!(
        parse_feature_with_dialect(Some("01-gap"), blank_before_row, Dialect::Markdown)
            .expect_err("reject blank line after Examples separator"),
        error(
            8,
            "unexpected table row after blank line, start another Examples: section"
        )
    );

    let blank_in_datatable = "\
# Feature: GapTable
### Scenario: Table
- Then results
  | field | value |

  | out | 1 |
";
    assert_eq!(
        parse_feature_with_dialect(Some("01-gap-dt"), blank_in_datatable, Dialect::Markdown)
            .expect_err("reject blank line inside DataTable"),
        error(6, "unexpected table row after blank line")
    );

    let fence_after_break = "\
# Feature: FenceAfterBreak
### Scenario: Broken
- Given payload
---
```json
{\"a\": 1}
```
- Then a is 1
";
    assert_eq!(
        parse_feature_with_dialect(Some("01-break-fence"), fence_after_break, Dialect::Markdown)
            .expect_err("reject JSON fence after thematic break"),
        error(5, "unexpected attachment after thematic break")
    );

    let adjacent = "\
# Feature: AdjacentBackticks
### Scenario Outline: <a><b>
- Given label is \"`<a><b>`\"
- Then out is \"<a><b>\"
#### Examples:
| a | b |
| --- | --- |
| x` | y |
";
    let feature = parse_feature_with_dialect(Some("01-adj"), adjacent, Dialect::Markdown)
        .expect("preserve literal backticks inside adjacent placeholder values");
    assert_eq!(feature.scenarios[0].input["label"], "`x`y`");

    for classic in [
        "Feature: Doc\nScenario: S\n  When act\n    \"\"\"json\n    {\"a\":1}\n    \"\"\"\n  Then out is 1\n",
        "Feature: Bg\nBackground:\n  When act\n    | field | value |\n    | a | 1 |\nScenario: S\n  Then out is 1\n",
    ] {
        assert_eq!(
            parse_feature(Some("01-when"), classic).expect_err(classic),
            error(3, "When steps do not take DataTable or JSON attachments")
        );
    }
}

#[test]
fn markdown_list_stack_tabs_ordered_lists_comments_tags_and_examples_break_hold() {
    let two_space_unclosed = "\
# Feature: ListContinueUnclosed
- Prose bullet
  Continuation paragraph in bullet.
  ```text
  unclosed
### Scenario: Next
- Then out is 1
";
    assert_eq!(
        parse_feature_with_dialect(Some("01-unclosed"), two_space_unclosed, Dialect::Markdown)
            .expect_err("reject unclosed fence after 2-space list continuation"),
        error(4, "unterminated code fence")
    );

    let nested_after_closed = "\
# Feature: ListNestedFences
- Bullet
  Continuation paragraph keeps list indent.
  ```text
  first
  ```

    ```markdown
  ## Rule: Injected
    ```

  ```text
  second fence closed at 4 spaces
    ```

  ```text
  third fence closed at 5 spaces
     ```

1. First ordered item
   Continuation keeps indent 3.
    ```markdown
   ## Rule: OrderedInjected
    ```

- ```text
  bullet line fence in description
  ```

-   A note
    <!--
    comment inside 4-space list item
    -->
    Still in list note.

### Scenario: Real
-   Given payload
\t```json
\t{\"x\": 1}
\t```
-\tWhen run
-\tThen x is 1
";
    let feature =
        parse_feature_with_dialect(Some("01-lists"), nested_after_closed, Dialect::Markdown)
            .expect("parse list continuations, multi-fences, tabs, ordered list, and comments");
    assert_eq!(feature.rules, Vec::<String>::new());
    assert_eq!(feature.scenarios.len(), 1);
    assert_eq!(feature.scenarios[0].input["x"], 1);
}

#[test]
fn markdown_bullet_fence_tags_and_examples_break_errors_hold() {
    let bullet_fence_in_scenario = "\
# Feature: BulletFenceStep
### Scenario: Bad
- ```json
  {\"a\": 1}
  ```
- Then a is 1
";
    assert_eq!(
        parse_feature_with_dialect(
            Some("01-bullet-fence"),
            bullet_fence_in_scenario,
            Dialect::Markdown
        )
        .expect_err("reject fence on bullet line inside Scenario"),
        error(
            3,
            "expected Given, When, Then, And, or But after list marker"
        )
    );

    assert_eq!(
        draft_slug(
            Some("01-draft"),
            "`@enum(speed: fast, slow) @slug(01-rate-limit)`\n# Feature: Later\n",
            Dialect::Markdown,
        ),
        Some("01-rate-limit".into())
    );

    let spaced_tag = "\
` @slug(01-spaced) `
# Feature: Spaced
### Scenario: Ok
- Then x is 1
";
    let spaced = parse_feature_with_dialect(Some("01-other"), spaced_tag, Dialect::Markdown)
        .expect("parse spaced inline-code tag");
    assert_eq!(spaced.slug, "01-spaced");

    let fence_after_examples_break = "\
# Feature: ExamplesBreakFence
### Scenario Outline: <x>
- Given val is 1
- Then result is <x>
#### Examples:
| x |
| --- |
| 1 |
---
```json
{}
```
";
    assert_eq!(
        parse_feature_with_dialect(
            Some("01-ex-break"),
            fence_after_examples_break,
            Dialect::Markdown
        )
        .expect_err("report thematic break on JSON fence after Examples"),
        error(10, "unexpected attachment after thematic break")
    );
}

#[test]
fn markdown_ordered_fences_examples_nested_lists_and_comment_pop_hold() {
    for bad in [
        "# Feature: OrdStep\n### Scenario: Bad\n- Given a is 1\n1. ```json\n   {}\n   ```\n- Then a is 1\n",
        "# Feature: OrdParen\n### Scenario: Bad\n- Given a is 1\n1) ```json\n   {}\n   ```\n- Then a is 1\n",
        "# Feature: OrdNoStep\n### Scenario: Bad\n1. ```json\n   {}\n   ```\n- Then a is 1\n",
        "# Feature: OrdBg\n### Background:\n- Given a is 1\n1. ```json\n   {}\n   ```\n### Scenario: Ok\n- Then a is 1\n",
        "# Feature: NestedListStep\n### Scenario: Bad\n- Given a is 1\n- - ```json\n    {}\n    ```\n- Then a is 1\n",
    ] {
        let err = parse_feature_with_dialect(Some("01-bad-list"), bad, Dialect::Markdown)
            .expect_err("reject non-bullet list-item fence in step section");
        assert!(err.contains(EXPECTED_MARKDOWN_CLAUSE), "{bad}\n{err}");
    }

    for bad in [
        "# Feature: ExBulletFence\n### Scenario Outline: <x>\n- Given x is 1\n- Then x is <x>\n#### Examples:\n| x |\n| --- |\n| 1 |\n- ```json\n  {}\n  ```\n",
        "# Feature: ExOrdFence\n### Scenario Outline: <x>\n- Given x is 1\n- Then x is <x>\n#### Examples:\n| x |\n| --- |\n| 1 |\n1. ```json\n   {}\n   ```\n",
    ] {
        let err = parse_feature_with_dialect(Some("01-ex-fence"), bad, Dialect::Markdown)
            .expect_err("reject list-item fence inside Examples");
        assert_eq!(
            err,
            error(9, "expected a pipe-delimited table row"),
            "{bad}"
        );
    }

    for good in [
        "# Feature: SameLineNested\n- - ```markdown\n    ## Rule: Injected\n    ```\n### Scenario: Ok\n- Then a is 1\n",
        "# Feature: SameLinePrettier\n-   - ```markdown\n      ## Rule: Injected\n      ```\n### Scenario: Ok\n- Then a is 1\n",
        "# Feature: CommentPop\n-   Note\n    <!--\n    hidden\n-->\n    ```markdown\n    ## Rule: Injected\n    ```\n### Scenario: Ok\n- Then a is 1\n",
    ] {
        let parsed = parse_feature_with_dialect(Some("01-good"), good, Dialect::Markdown)
            .expect("parse nested same-line list fence and comment-popped indented block");
        assert_eq!(parsed.rules, Vec::<String>::new(), "{good}");
    }
}

#[test]
fn markdown_list_containment_comments_wildcard_escape_and_tags_hold() {
    // CommonMark 4.6: the line that closes a comment stays HTML, so it opens no fence.
    let comment_fence = "# Feature: CommentFence4\n-   Note\n    <!--\n    comment\n    --> ```markdown\n    ## Rule: Injected\n    ```\n### Scenario: Real\n- Then a is 1\n";
    assert_eq!(
        parse_feature_with_dialect(Some("01-nested"), comment_fence, Dialect::Markdown)
            .expect_err("a heading after a comment-led line is nested in the item"),
        error(6, HIDDEN_SECTION_HEADING)
    );
    for nested_heading in [
        "# Feature: HeadingInList\n- Prose\n\n  ## Rule: Nested\n\n### Scenario: Real\n- Then a is 1\n",
        "# Feature: OrdHeadingInList\n1. First\n\n   ## Rule: Nested\n\n### Scenario: Real\n- Then a is 1\n",
    ] {
        assert_eq!(
            parse_feature_with_dialect(Some("01-nested"), nested_heading, Dialect::Markdown)
                .expect_err("a heading nested in a list item is not compiled"),
            error(4, HIDDEN_SECTION_HEADING),
            "{nested_heading}"
        );
    }
    for nested_prose in [
        "# Feature: NestedProseBullet\n- Outer\n  - Given x is 1 is prose\n- \\* second note\n### Scenario: Real\n- Then a is 1\n",
        "# Feature: CommentTrail\n- Note\n  <!--\n  comment\n  --> text\n     ```markdown\n  ## Rule: Injected\n     ```\n### Scenario: Real\n- Then a is 1\n",
        "# Feature: CommentReopen\n-   Note\n    <!--\n    one\n--> <!--\ntwo\n-->\n### Scenario: Real\n- Then a is 1\n",
    ] {
        let parsed = parse_feature_with_dialect(Some("01-nested"), nested_prose, Dialect::Markdown)
            .expect("ignore headings and prose nested inside lists");
        assert_eq!(parsed.rules, Vec::<String>::new(), "{nested_prose}");
    }

    let nested_step =
        "# Feature: NestedStep\n### Scenario: S\n- Given a is 1\n  - And b is 2\n- Then a is 1\n";
    assert_eq!(
        parse_feature_with_dialect(Some("01-ns"), nested_step, Dialect::Markdown)
            .expect_err("reject nested step inside Scenario"),
        error(4, EXPECTED_MARKDOWN_CLAUSE)
    );

    let comment_ex = "\
# Feature: CommentTableClose
### Scenario Outline: <x>
- Given a is 1
- Then x is <x>
#### Examples:
| x |
| --- |
| 1 |
<!--
closed
--> | 2 |
";
    assert_eq!(
        parse_feature_with_dialect(Some("01-cex"), comment_ex, Dialect::Markdown)
            .expect_err("close Examples table on multi-line comment"),
        error(
            11,
            "unexpected table row after blank line, start another Examples: section"
        )
    );

    let empty_item = "\
# Feature: EmptyItem
-

    ```markdown
## Rule: Real
    ```
### Scenario: Ok
- Then a is 1
";
    let empty_parsed = parse_feature_with_dialect(Some("01-empty"), empty_item, Dialect::Markdown)
        .expect("end empty list item after blank line");
    assert_eq!(empty_parsed.rules, ["Real"]);

    let escaped_star = "\
# Feature: EscapedStar
### Scenario: Wildcard
- Given a is 1
- \\* b is 2
- Then b is 2
";
    let star = parse_feature_with_dialect(Some("01-star"), escaped_star, Dialect::Markdown)
        .expect("accept escaped wildcard bullet step");
    assert_eq!(star.scenarios[0].input["b"], 2);

    assert_eq!(
        draft_slug(
            Some("01-file"),
            "`@slug (01-rate-limit)`\n# Feature: SpaceBeforeParen\n",
            Dialect::Markdown,
        ),
        Some("01-file".into())
    );
}

#[test]
fn wave8_comment_blank_lines_and_draft_slug_header_rules_hold() {
    let blank_in_list_comment = "\
# Feature: BlankCommentInList
- Note
  <!--

  -->
  ## Rule: Injected
### Scenario: Real
- Then a is 1
";
    assert_eq!(
        parse_feature_with_dialect(Some("01-blc"), blank_in_list_comment, Dialect::Markdown)
            .expect_err("blank lines inside a list HTML comment keep the list open"),
        error(6, HIDDEN_SECTION_HEADING)
    );

    let step_comment_fence = "\
# Feature: StepCommentFence
### Scenario: Json
- Given payload
  <!--

  -->
  ```json
  {\"a\": 1}
  ```
- Then a is 1
";
    let step_parsed =
        parse_feature_with_dialect(Some("01-scf"), step_comment_fence, Dialect::Markdown)
            .expect("preserve step fence across blank comment line");
    assert_eq!(step_parsed.scenarios[0].input["a"], 1);

    let indented_reopen = "\
# Feature: IndentedReopen
-   Note
    <!--
    one
    --> <!--
    two
    -->
### Scenario: Real
- Then a is 1
";
    parse_feature_with_dialect(Some("01-ir"), indented_reopen, Dialect::Markdown)
        .expect("accept indented comment close followed by reopen");

    for bad in [
        "@slug(01-real) is prose\nFeature: F\n",
        "@bad\n@slug(01-real)\nFeature: F\n",
        "@slug(01-a)\n@slug(01-b)\nFeature: F\n",
    ] {
        assert_eq!(
            draft_slug(Some("01-file"), bad, Dialect::Classic),
            Some("01-file".into()),
            "{bad}"
        );
    }
    assert_eq!(
        draft_slug(
            Some("01-file"),
            "@enum(s: a, b) @slug(01-real)\nFeature: F\n",
            Dialect::Classic,
        ),
        Some("01-real".into())
    );
    for bad in [
        "`@foo` `@slug(01-real)`\n# Feature: F\n",
        "`@slug(01-real)` is prose\n# Feature: F\n",
        "`@bad`\n`@slug(01-real)`\n# Feature: F\n",
        "`@slug(01-a)`\n`@slug(01-b)`\n# Feature: F\n",
    ] {
        assert_eq!(
            draft_slug(Some("01-file"), bad, Dialect::Markdown),
            Some("01-file".into()),
            "{bad}"
        );
    }
    for good in [
        "`@enum(s: a, b)` `@slug(01-real)`\n# Feature: F\n",
        "@enum(s: a, b) @slug(01-real)\n# Feature: F\n",
    ] {
        assert_eq!(
            draft_slug(Some("01-file"), good, Dialect::Markdown),
            Some("01-real".into()),
            "{good}"
        );
    }
}

#[test]
fn wave9_duplicate_enum_draft_slug_and_comment_list_items_hold() {
    for dup in [
        "`@enum(mode: a)`\n`@enum(mode: b)`\n`@slug(01-real)`\n# Feature: F\n",
        "@enum(mode: a)\n@enum(mode: b)\n@slug(01-real)\n# Feature: F\n",
    ] {
        assert_eq!(
            draft_slug(Some("09-hint"), dup, Dialect::Markdown),
            Some("09-hint".into()),
            "{dup}"
        );
    }

    let inline_comment_item = "\
# Feature: ListComments
- <!-- inline comment -->

  ```json
  {}
  ```

  ## Rule: NestedRule

### Scenario: Real
- Then a is 1
";
    let multiline_comment_item = "\
# Feature: ListComments
- <!--
  multiline comment
  -->

  ### Scenario: NestedScenario

### Scenario: Real
- Then a is 1
";
    for (source, line) in [(inline_comment_item, 8), (multiline_comment_item, 6)] {
        assert_eq!(
            parse_feature_with_dialect(Some("01-lc"), source, Dialect::Markdown)
                .expect_err("keep indented blocks inside comment-only list items"),
            error(line, HIDDEN_SECTION_HEADING),
            "{source}"
        );
    }

    let bad_step_comment = "\
# Feature: BadStep
### Scenario: Reject comment bullet
- <!--
  multiline comment
  -->
";
    assert!(
        parse_feature_with_dialect(Some("01-bs"), bad_step_comment, Dialect::Markdown).is_err()
    );
}

#[test]
fn markdown_list_padding_tab_and_five_space_code_hold() {
    let four_space = "\
# Feature: FourSpacePadding
-   <!-- inline -->

  ## Rule: Exits to top level

### Scenario: Real
- Then a is 1
";
    let f1 = parse_feature_with_dialect(Some("01-four"), four_space, Dialect::Markdown)
        .expect("4-space comment bullet sets content_col=4 so 2-space heading exits list");
    assert!(f1.rules.iter().any(|r| r == "Exits to top level"));

    let tab_bullet = "\
# Feature: TabBullet
-\t<!-- inline -->

  ## Rule: Exits after tab bullet

### Scenario: Real
- Then a is 1
";
    let f2 = parse_feature_with_dialect(Some("01-tab"), tab_bullet, Dialect::Markdown)
        .expect("tab expands to tab stop 4 so 2-space heading exits list");
    assert!(f2.rules.iter().any(|r| r == "Exits after tab bullet"));

    let two_space_text = "\
# Feature: CommentThenText
- <!-- inline -->   text

  ## Rule: Stays inside 2-space list item

### Scenario: Real
- Then a is 2
";
    assert_eq!(
        parse_feature_with_dialect(Some("01-txt"), two_space_text, Dialect::Markdown)
            .expect_err("2-space bullet keeps 2-space heading inside list item"),
        error(4, HIDDEN_SECTION_HEADING)
    );

    let five_space_code = "\
# Feature: FiveSpaceCode
-     <!-- open comment inside indented code block in list item

### Scenario: Real
- Then a is 1
";
    let f4 = parse_feature_with_dialect(Some("01-code"), five_space_code, Dialect::Markdown)
        .expect("5-space bullet starts indented code without opening HTML comment");
    assert_eq!(f4.scenarios.len(), 1);
}

#[test]
fn markdown_nested_five_space_bullet_is_indented_code_not_step() {
    let in_desc = "\
# Feature: NestedFiveSpaceCode
- *     <!-- open comment inside nested indented code block

### Scenario: Real
- Given a is 1
- Then x is 1
";
    let feature = parse_feature_with_dialect(Some("01-nested"), in_desc, Dialect::Markdown)
        .expect("nested 5-space bullet opens indented code without HTML comment");
    assert_eq!(feature.scenarios.len(), 1);
    assert_eq!(feature.scenarios[0].input["a"], 1);
    assert_eq!(feature.scenarios[0].output["x"], 1);

    let in_scenario = "\
# Feature: NestedStepCode
### Scenario: Reject code bullet
- *     Given b is 2
";
    let err = parse_feature_with_dialect(Some("01-stepcode"), in_scenario, Dialect::Markdown)
        .expect_err("nested 5-space bullet must emit bullet: None rather than step");
    assert!(err.contains("expected a step"), "{err}");

    let lines: Vec<_> = markdown::Scanner::new("- *     b is 2\n")
        .filter_map(Result::ok)
        .collect();
    assert!(lines.iter().any(|item| matches!(
        item,
        MdItem::Line {
            bullet: None,
            text,
            ..
        } if text == "- *     b is 2"
    )));
}

#[test]
fn markdown_empty_html_comments_close_on_their_own_line() {
    let source = "\
# Feature: EmptyComments
<!-->
### Scenario: First
- Given a is 1
- Then x is 1
<!--->
### Scenario: Second
- Given a is 2
- Then x is 2
<!-- later -->
";
    let feature = parse_feature_with_dialect(Some("01-empty"), source, Dialect::Markdown)
        .expect("`<!-->` and `<!--->` are closed comments");
    assert_eq!(feature.scenarios.len(), 2);
    assert_eq!(feature.scenarios[0].input["a"], 1);
    assert_eq!(feature.scenarios[1].input["a"], 2);
}

#[test]
fn markdown_list_markers_that_cannot_interrupt_a_paragraph_stay_text() {
    let year_wrap = "\
# Feature: YearWrap
Updated in
2024. See below:

      Given x is 1

### Scenario: Real
- Then a is 1
";
    let feature = parse_feature_with_dialect(Some("01-year"), year_wrap, Dialect::Markdown)
        .expect("`2024.` continues the paragraph, so the indented block stays code");
    assert_eq!(feature.scenarios.len(), 1);

    for underline in ["-", "*"] {
        let source = format!(
            "# Feature: Underline\nOverview\n{underline}\n  ## Rule: AfterParagraph\n### Scenario: Real\n- Then a is 1\n"
        );
        let feature = parse_feature_with_dialect(Some("01-under"), &source, Dialect::Markdown)
            .expect("an empty list item cannot interrupt a paragraph");
        assert_eq!(feature.rules, ["AfterParagraph"], "underline {underline}");
    }
}

#[test]
fn markdown_lazy_continuation_keeps_the_list_item_open() {
    let source = "\
# Feature: Lazy
- First line
second line lazily continues
  ## Rule: InsideTheItem
### Scenario: Real
- Then a is 1
";
    assert_eq!(
        parse_feature_with_dialect(Some("01-lazy"), source, Dialect::Markdown)
            .expect_err("lazy continuation keeps the heading inside the item"),
        error(4, HIDDEN_SECTION_HEADING)
    );

    let siblings = "\
# Feature: Siblings
1. first
2. second
## Rule: Top
### Scenario: Real
- Then a is 1
";
    let feature = parse_feature_with_dialect(Some("01-sib"), siblings, Dialect::Markdown)
        .expect("an ordered sibling is a new item, not a continuation");
    assert_eq!(feature.rules, ["Top"]);
}

const REAL_SCENARIO: &str = "### Scenario: Real\n- Given a is 2\n- Then x is 2\n";

fn parse_md(source: &str) -> Result<FeatureSpec, String> {
    parse_feature_with_dialect(Some("01-cm"), source, Dialect::Markdown)
}

fn scenario_titles(feature: &FeatureSpec) -> Vec<&str> {
    feature
        .scenarios
        .iter()
        .map(|scenario| scenario.title.as_str())
        .collect()
}

fn assert_hidden_heading(source: &str, line: usize) {
    assert_eq!(
        parse_md(source).expect_err("a hidden section heading must not pass"),
        error(line, HIDDEN_SECTION_HEADING),
        "{source:?}"
    );
}

#[test]
fn markdown_indented_line_continues_an_open_paragraph() {
    // CommonMark 4.4: indented code cannot interrupt a paragraph.
    assert_hidden_heading(
        &format!("# Feature: Cont\nIntro\n    ### Scenario: Hidden\n{REAL_SCENARIO}"),
        3,
    );
    // The continued paragraph keeps the item open for a later lazy line.
    assert_hidden_heading(
        &format!(
            "# Feature: Cont\n- item\n      continued\nlazy\n  ### Scenario: Hidden\n{REAL_SCENARIO}"
        ),
        5,
    );
    // An ATX heading ends the paragraph, so an inline comment cannot span past it.
    let open_comment = format!(
        "# Feature: Cont\nIntro\n    <!-- multi\n### Scenario: Hidden\n- Given a is 1\n- Then x is 1\n-->\n{REAL_SCENARIO}"
    );
    assert_eq!(
        parse_md(&open_comment).expect_err("a continuation line cannot open a block comment"),
        error(3, "unterminated HTML comment")
    );
    let pipe_row = "# Feature: Pipe\n### Scenario: S\n- Then results\n      | a | b |\n";
    assert_eq!(
        parse_md(pipe_row).expect_err("an over-indented table row stays code"),
        error(4, EXPECTED_MARKDOWN_CLAUSE)
    );
}

#[test]
fn markdown_html_comment_block_closes_an_open_paragraph() {
    // CommonMark 4.6: HTML block type 2 interrupts a paragraph.
    let code =
        format!("# Feature: Html\nIntro\n<!-- c -->\n    ### Scenario: Code\n{REAL_SCENARIO}");
    let feature = parse_md(&code).expect("indented code after an HTML block");
    assert_eq!(scenario_titles(&feature), ["Real"]);
    assert_hidden_heading(
        &format!(
            "# Feature: Html\nIntro\n<!-- c -->\n2. item\n   ### Scenario: Hidden\n   - Given a is 1\n   - Then x is 1\n{REAL_SCENARIO}"
        ),
        5,
    );
}

#[test]
fn markdown_blockquote_after_a_list_item_closes_the_list() {
    let source = format!(
        "# Feature: Quote\n- First item\n> quote\n  ### Scenario: Dropped\n  - Given a is 1\n  - Then x is 1\n{REAL_SCENARIO}"
    );
    let feature = parse_md(&source).expect("a blockquote is not a lazy continuation");
    assert_eq!(scenario_titles(&feature), ["Dropped", "Real"]);
    assert_eq!(feature.scenarios[0].input["a"], 1);
}

#[test]
fn markdown_empty_atx_heading_closes_the_list() {
    for empty in ["##", "## ", "## ##", "#"] {
        let source = format!(
            "# Feature: Empty\n- First item\n{empty}\n  ### Scenario: Dropped\n  - Given a is 1\n  - Then x is 1\n{REAL_SCENARIO}"
        );
        let feature = parse_md(&source).expect("an empty heading is a heading");
        assert_eq!(scenario_titles(&feature), ["Dropped", "Real"], "{empty:?}");
    }
}

#[test]
fn markdown_backtick_info_with_backtick_is_not_a_fence() {
    assert_hidden_heading(
        &format!(
            "# Feature: Info\n- First item\n```a`b\n  ### Scenario: Hidden\n  - Given a is 1\n  - Then x is 1\n{REAL_SCENARIO}"
        ),
        4,
    );
}

#[test]
fn markdown_escaped_comment_opener_is_text() {
    let source = format!("# Feature: Escape\nUse \\<!-- literally\n{REAL_SCENARIO}");
    let feature = parse_md(&source).expect("an escaped `<` does not open a comment");
    assert_eq!(scenario_titles(&feature), ["Real"]);

    let escaped_backslash =
        format!("# Feature: Escape\nText \\\\<!--\n### Scenario: Hidden\n-->\n{REAL_SCENARIO}");
    assert_eq!(
        parse_md(&escaped_backslash).expect_err("an escaped backslash leaves `<!--` live"),
        error(2, "unterminated HTML comment")
    );
}

#[test]
fn markdown_unicode_whitespace_is_not_markdown_whitespace() {
    for fake in [
        "###\u{a0}Scenario: Fake",
        "\u{a0}### Scenario: Fake",
        "###\u{2003}Scenario: Fake",
    ] {
        assert_hidden_heading(
            &format!("# Feature: Nbsp\n{fake}\n- Given a is 1\n- Then x is 1\n{REAL_SCENARIO}"),
            2,
        );
    }
    // A line holding only U+00A0 is not blank, so it lazily continues the item.
    assert_hidden_heading(
        &format!("# Feature: Nbsp\n- First item\n\u{a0}\n  ### Scenario: Hidden\n{REAL_SCENARIO}"),
        4,
    );
}

#[test]
fn markdown_section_headings_hidden_in_containers_are_rejected() {
    for (source, line) in [
        ("# Feature: Q\n> ### Scenario: Hidden\n", 2),
        ("# Feature: Q\n- ### Scenario: Hidden\n", 2),
        ("# Feature: Q\n1. ## Rule: Hidden\n", 2),
        ("# Feature: Q\n- item\n  ## Rule: Hidden\n", 3),
        ("# Feature: Q\n## Rule: R\n- > #### Scenario: Hidden\n", 3),
    ] {
        assert_hidden_heading(&format!("{source}{REAL_SCENARIO}"), line);
    }
}

fn textual_scenario_headings(source: &str) -> usize {
    source
        .lines()
        .filter(|line| {
            let mut text = line.trim_start();
            loop {
                let next = text
                    .strip_prefix('>')
                    .or_else(|| text.strip_prefix(['-', '*', '+']))
                    .or_else(|| {
                        let digits = text.bytes().take_while(u8::is_ascii_digit).count();
                        (digits > 0)
                            .then(|| text[digits..].strip_prefix(['.', ')']))
                            .flatten()
                    });
                match next {
                    Some(rest) => text = rest.trim_start(),
                    None => break,
                }
            }
            let hashes = text.bytes().take_while(|&byte| byte == b'#').count();
            (1..=6).contains(&hashes) && text[hashes..].trim_start().starts_with("Scenario:")
        })
        .count()
}

#[test]
fn markdown_never_compiles_fewer_scenarios_than_headings_silently() {
    let hidden = [
        "Intro\n    ### Scenario: Hidden\n",
        "- item\n      continued\nlazy\n  ### Scenario: Hidden\n",
        "Intro\n<!-- c -->\n2. item\n   ### Scenario: Hidden\n",
        "- First item\n> quote\n  ### Scenario: Dropped\n  - Given a is 1\n  - Then x is 1\n",
        "- First item\n##\n  ### Scenario: Dropped\n  - Given a is 1\n  - Then x is 1\n",
        "- First item\n```a`b\n  ### Scenario: Hidden\n",
        "###\u{a0}Scenario: Fake\n- Given a is 1\n- Then x is 1\n",
        "- First item\n\u{a0}\n  ### Scenario: Hidden\n",
        "> ### Scenario: Hidden\n",
        "- item\n  ### Scenario: Hidden\n",
        "1. > ### Scenario: Hidden\n",
        "Intro\n    <!-- multi\n### Scenario: Hidden\n- Given a is 1\n- Then x is 1\n-->\n",
        "### \u{a0}Scenario: Lost\n",
        "```<!-- ` -->\n### Scenario: Lost\n- Given a is 1\n- Then x is 1\n```\n",
        "<!-- c --> ```\n### Scenario: Lost\n- Given a is 1\n- Then x is 1\n```\n",
    ];
    for prefix in hidden {
        let source = format!("# Feature: Guard\n{prefix}{REAL_SCENARIO}");
        if let Ok(feature) = parse_md(&source) {
            assert_eq!(
                feature.scenarios.len(),
                textual_scenario_headings(&source),
                "{source:?}"
            );
        }
    }
}

#[test]
fn markdown_fence_is_classified_from_the_raw_line() {
    let steps = "- Given a is 1\n- Then x is 1\n";
    // Each opener is paragraph or HTML block text in CommonMark, so the scenario below it is
    // visible and the later fence runs to the end of the file.
    for opener in [
        "```<!-- ` -->",
        "``<!-- x -->`",
        "<!-- c --> ```",
        "<!-- c -->```",
    ] {
        let source =
            format!("# Feature: Fence\n{opener}\n### Scenario: A\n{steps}```\n{REAL_SCENARIO}");
        assert_eq!(
            parse_md(&source).expect_err("a fence built by removing a comment must not pass"),
            error(6, "unterminated code fence"),
            "{source:?}"
        );
    }

    // CommonMark closes the length-3 tilde fence on line 3, so Scenario A is visible.
    let longer = format!(
        "# Feature: Fence\n~~~<!-- x -->~\n~~~\n### Scenario: A\n{steps}~~~~\n{REAL_SCENARIO}"
    );
    assert_eq!(
        parse_md(&longer).expect_err("a comment must not lengthen a fence"),
        error(7, "unterminated code fence")
    );

    assert_hidden_heading(
        &format!(
            "# Feature: Fence\n- ```<!-- ` -->\n  ### Scenario: Hidden\n  ```\n{REAL_SCENARIO}"
        ),
        3,
    );

    let commented_info = "# Feature: Fence\n### Scenario: S\n- Given the note\n```json <!-- c -->\n{\"note\": 1}\n```\n- Then x is 1\n";
    parse_md(commented_info).expect("a comment in a valid fence's info string is stripped");
}

#[test]
fn markdown_keyword_heading_with_unicode_space_is_rejected() {
    for heading in [
        "##  \u{a0}Rule: Named",
        "## \u{a0}Rule: Named",
        "## \u{2003}Rule: Named",
        "## \u{200b}Rule: Named",
        "## \u{feff}Rule: Named",
        "## Rule\u{a0}: Named",
        "## \u{200e}Rule: Named",
        "## \u{200f}Rule: Named",
        "## \u{ad}Rule: Named",
        "## \u{2060}Rule: Named",
        "## \u{180e}Rule: Named",
        "## \u{202e}Rule: Named",
        "## \u{fe0f}Rule: Named",
        "## Rule\u{ad}: Named",
        "## Rule\u{200e}: Named",
        "### Scenario\u{200f} Outline: Lost",
        // A keyword glued to prose by an invisible character fails closed, as U+00A0 does.
        "## Rule\u{ad}of\u{ad}thumb",
        "## Feature\u{200e}d items",
        "## \u{a0}Background:",
        "## \u{a0}Feature: Again",
        "### \u{a0}Scenario: Lost",
        "### \u{a0}Scenario Outline: Lost",
        "### Scenario\u{a0}Outline: Lost",
        "### \u{3000}Scenario Template: Lost",
        "#### \u{a0}Examples:",
        "#### \u{a0}Scenarios:",
    ] {
        let source = format!("# Feature: Space\n{heading}\n{REAL_SCENARIO}");
        assert_eq!(
            parse_md(&source).expect_err("a disguised keyword heading must not pass"),
            error(2, UNICODE_SPACE_HEADING),
            "{heading:?}"
        );
    }

    for hidden in [
        "> ### \u{200b}Scenario: Hidden",
        "###\u{200b}Scenario: Hidden",
        "###\u{200e}Scenario: Hidden",
        "###\u{ad}Scenario: Hidden",
        "> ### \u{180e}Scenario: Hidden",
        "- ### \u{200f}Scenario: Hidden",
        "\u{2060}### Scenario: Hidden",
    ] {
        assert_hidden_heading(&format!("# Feature: Space\n{hidden}\n{REAL_SCENARIO}"), 2);
    }

    let in_outline = "# Feature: Space\n### Scenario Outline: O\n- Given a is <a>\n- Then x is <a>\n#### \u{a0}Examples:\n| a |\n| 1 |\n";
    assert_eq!(
        parse_md(in_outline).expect_err("a disguised Examples heading must not pass"),
        error(5, UNICODE_SPACE_HEADING)
    );

    for prose in [
        "## Rule-of-thumb notes",
        "## Featured\u{a0}items",
        "## \u{a0}Overview",
        "## Backgrounder",
        "## \u{200e}Overview",
        "## Over\u{ad}view",
    ] {
        let source = format!("# Feature: Space\n{prose}\n{REAL_SCENARIO}");
        let feature = parse_md(&source).expect("a prose heading stays prose");
        assert_eq!(scenario_titles(&feature), ["Real"], "{prose:?}");
    }
}

#[test]
fn markdown_setext_keyword_heading_with_unicode_space_is_rejected() {
    for (heading, underline) in [
        ("\u{a0}Rule: Named", "---"),
        ("\u{a0}Scenario: Lost", "==="),
        ("\u{200b}Background:", "---"),
        ("\u{200e}Rule: Named", "---"),
        ("\u{ad}Scenario: Lost", "==="),
    ] {
        let source = format!("# Feature: Setext\n{heading}\n{underline}\n{REAL_SCENARIO}");
        assert_eq!(
            parse_md(&source).expect_err("a setext keyword heading must not pass"),
            error(2, MARKDOWN_SYNTAX),
            "{heading:?}"
        );
    }
}

#[test]
fn markdown_step_items_with_unicode_space_are_steps_or_rejected() {
    for item in [
        "- \u{a0}Given a is 1",
        "- Given\u{a0}a is 1",
        "* \u{3000}Given a is 1",
    ] {
        let source = format!("# Feature: Steps\n### Scenario: S\n{item}\n- Then x is 1\n");
        let feature = parse_md(&source).expect("a list item holding a step is a step");
        assert_eq!(feature.scenarios[0].input["a"], 1, "{item:?}");
    }
    for (body, line, message) in [
        (
            "- \u{200b}Given a is 1\n- Then x is 1\n",
            3,
            "expected Given, When, Then, And, or But after list marker",
        ),
        (
            "-\u{a0}Given a is 1\n- Then x is 1\n",
            3,
            EXPECTED_MARKDOWN_CLAUSE,
        ),
        (
            "- Given a is 1\n\u{a0}- Then x is 1\n",
            4,
            EXPECTED_MARKDOWN_CLAUSE,
        ),
    ] {
        let source = format!("# Feature: Steps\n### Scenario: S\n{body}");
        assert_eq!(
            parse_md(&source).expect_err("a disguised step must not pass"),
            error(line, message),
            "{body:?}"
        );
    }
}

/// The soft hyphen, zero width space, word joiner, a BOM past byte 0, a variation selector
/// and a format character outside `Default_Ignorable_Code_Point`.
const INVISIBLE: [char; 6] = [
    '\u{ad}', '\u{200b}', '\u{2060}', '\u{feff}', '\u{fe0f}', '\u{fff9}',
];
const BODY_SECTIONS: [&str; 5] = [
    "Rule",
    "Background",
    "Scenario",
    "Scenario Outline",
    "Scenario Template",
];

/// Every spelling of `keyword` with `invisible` between two of its letters.
fn split_spellings(keyword: &str, invisible: char) -> Vec<String> {
    let chars: Vec<char> = keyword.chars().collect();
    (1..chars.len())
        .filter(|&at| chars[at - 1] != ' ' && chars[at] != ' ')
        .map(|at| {
            let (head, tail) = chars.split_at(at);
            head.iter().chain(&[invisible]).chain(tail).collect()
        })
        .collect()
}

fn assert_parse_error(result: Result<FeatureSpec, String>, line: usize, message: &str) {
    assert_eq!(
        result.expect_err("a keyword split by an invisible character must not pass"),
        error(line, message)
    );
}

#[test]
fn markdown_keyword_split_by_invisible_character_is_rejected() {
    let outline = "### Scenario Outline: O\n- Given a is <a>\n- Then x is <a>\n";
    for invisible in INVISIBLE {
        for split in split_spellings("Feature", invisible) {
            let source = format!("# {split}: Split\n{REAL_SCENARIO}");
            assert_parse_error(parse_md(&source), 1, INVISIBLE_KEYWORD);
        }
        for keyword in BODY_SECTIONS {
            for split in split_spellings(keyword, invisible) {
                let heading = format!("## {split}: Named");
                let before = format!("# Feature: Split\n{heading}\n{REAL_SCENARIO}");
                assert_parse_error(parse_md(&before), 2, INVISIBLE_KEYWORD);
                let after = format!("# Feature: Split\n{REAL_SCENARIO}{heading}\n");
                assert_parse_error(parse_md(&after), 5, INVISIBLE_KEYWORD);
                let quoted = format!("# Feature: Split\n> ### {split}: Hidden\n{REAL_SCENARIO}");
                assert_hidden_heading(&quoted, 2);
                let listed = format!("# Feature: Split\n- ### {split}: Hidden\n{REAL_SCENARIO}");
                assert_hidden_heading(&listed, 2);
                let setext = format!("# Feature: Split\n{split}: Lost\n===\n{REAL_SCENARIO}");
                assert_parse_error(parse_md(&setext), 2, MARKDOWN_SYNTAX);
            }
        }
        for keyword in ["Examples", "Scenarios"] {
            for split in split_spellings(keyword, invisible) {
                let source = format!("# Feature: Split\n{outline}#### {split}:\n| a |\n| 1 |\n");
                assert_parse_error(parse_md(&source), 5, INVISIBLE_KEYWORD);
            }
        }
        for keyword in STEP_KEYWORDS {
            for split in split_spellings(keyword, invisible) {
                let in_scenario = format!(
                    "# Feature: Split\n### Scenario: S\n- Given a is 1\n- {split} b is 1\n- Then x is 1\n"
                );
                assert_parse_error(parse_md(&in_scenario), 4, INVISIBLE_KEYWORD);
                let in_description = format!("# Feature: Split\n- {split} a is 1\n{REAL_SCENARIO}");
                assert_parse_error(parse_md(&in_description), 2, INVISIBLE_KEYWORD);
                let paragraph = format!("# Feature: Split\n{split} a is 1\n{REAL_SCENARIO}");
                assert_parse_error(parse_md(&paragraph), 2, MARKDOWN_SYNTAX);
            }
        }
        for heading in [
            format!("## Rule{invisible}: Named"),
            format!("## {invisible}Rule: Named"),
            format!("### Scenario{invisible} Outline: Lost"),
        ] {
            let source = format!("# Feature: Split\n{heading}\n{REAL_SCENARIO}");
            let message = parse_md(&source)
                .expect_err("a keyword beside an invisible character must not pass");
            assert!(
                [error(2, INVISIBLE_KEYWORD), error(2, UNICODE_SPACE_HEADING)].contains(&message),
                "{heading:?}: {message}"
            );
        }
        assert_hidden_heading(
            &format!("# Feature: Split\n{invisible}### Scenario: Hidden\n{REAL_SCENARIO}"),
            2,
        );
        let touching = format!("# Feature: Split\n> ### Rule{invisible}: Hidden\n{REAL_SCENARIO}");
        assert_hidden_heading(&touching, 2);
        for item in [
            format!("{invisible}Given a is 1"),
            format!("Given{invisible} a is 1"),
        ] {
            let source = format!("# Feature: Split\n- {item}\n{REAL_SCENARIO}");
            assert_parse_error(
                parse_md(&source),
                2,
                "unexpected Gherkin step outside Scenario or Background",
            );
        }
    }
}

#[test]
fn markdown_prose_with_an_invisible_character_still_parses() {
    for invisible in INVISIBLE {
        for prose in [
            format!("## Over{invisible}view"),
            format!("## Fea{invisible}tured items"),
            format!("## Ru{invisible}les of thumb"),
            format!("#### Exam{invisible}ple: singular is not a keyword"),
            format!("Prose about a Sce{invisible}nario: inside"),
            format!("- Gi{invisible}vens are listed"),
            format!("> ### Over{invisible}view"),
        ] {
            let source = format!("# Feature: Prose\n{prose}\n{REAL_SCENARIO}");
            let feature = parse_md(&source).expect("prose stays prose");
            assert_eq!(scenario_titles(&feature), ["Real"], "{prose:?}");
        }
        let titled = format!(
            "# Feature: Prose\n## Rule: Na{invisible}med\n### Scenario: Lo{invisible}st\n- Given a is 1\n- Then x is 1\n"
        );
        let feature = parse_md(&titled).expect("an invisible character in a title is kept");
        assert_eq!(feature.rules, [format!("Na{invisible}med")]);
        assert_eq!(scenario_titles(&feature), [format!("Lo{invisible}st")]);
    }
}

#[test]
fn classic_keyword_split_by_invisible_character_is_rejected() {
    let real = "  Scenario: Real\n    Given a is 2\n    Then x is 2\n";
    let outline = "  Scenario Outline: O\n    Given a is <a>\n    Then x is <a>\n";
    let parse = |source: &str| parse_feature(Some("01-cl"), source);
    for invisible in INVISIBLE {
        for split in split_spellings("Feature", invisible) {
            assert_parse_error(
                parse(&format!("{split}: Split\n{real}")),
                1,
                INVISIBLE_KEYWORD,
            );
        }
        for keyword in BODY_SECTIONS {
            for split in split_spellings(keyword, invisible) {
                let source = format!("Feature: Split\n  {split}: Named\n{real}");
                assert_parse_error(parse(&source), 2, INVISIBLE_KEYWORD);
            }
        }
        for keyword in ["Examples", "Scenarios"] {
            for split in split_spellings(keyword, invisible) {
                let source =
                    format!("Feature: Split\n{outline}    {split}:\n      | a |\n      | 1 |\n");
                assert_parse_error(parse(&source), 5, INVISIBLE_KEYWORD);
            }
        }
        for keyword in STEP_KEYWORDS {
            for split in split_spellings(keyword, invisible) {
                let source =
                    format!("Feature: Split\n  Scenario: S\n    {split} a is 1\n    Then x is 1\n");
                assert_parse_error(parse(&source), 3, INVISIBLE_KEYWORD);
            }
        }
        for line in [
            format!("{invisible}Scenario: Lost"),
            format!("Rule{invisible}: Lost"),
            format!("Given{invisible} a is 1"),
        ] {
            let source = format!("Feature: Split\n  {line}\n{real}");
            assert_parse_error(parse(&source), 2, INVISIBLE_KEYWORD);
        }

        let prose = format!(
            "Feature: Prose\n  Some de{invisible}scription\n  Over{invisible}view: notes\n  Rule: Na{invisible}med\n{real}"
        );
        let feature = parse(&prose).expect("prose with an invisible character stays prose");
        assert_eq!(feature.rules, [format!("Na{invisible}med")]);
        assert_eq!(scenario_titles(&feature), ["Real"]);
    }
}

#[test]
fn outlines_and_types_that_cannot_hold_name_the_reason() {
    let outline = "Feature: F\n Scenario Outline: <c>\n Given a is <a>\n Then ok is true\n";
    let plain = "Feature: F\n Scenario: S\n";
    for (source, reason) in [
        (outline.to_owned(), "requires Examples"),
        (
            format!("{outline} Examples:\n"),
            "a header and at least one row",
        ),
        (format!("{outline} Examples:\n | a |\n"), "distinct columns"),
        (
            format!("{outline} Examples:\n | a | a |\n | 1 | 2 |\n"),
            "distinct columns",
        ),
        (
            format!("{outline} Examples:\n | c | a |\n | x |\n"),
            "different number of columns",
        ),
        (
            format!("{outline} Examples:\n | c | a |\n | c | a |\n"),
            "repeats the header",
        ),
        (
            format!("{outline} Examples:\n | c | a |\n | x\\ny | 1 |\n"),
            "title must fit on one line",
        ),
        (
            format!("{plain} Given a is 1\n Then error is bad\n"),
            "reserved for wire rejections",
        ),
        (
            format!("@enum(e: x)\n{plain} Given a is 1\n Then r is 1\n"),
            "@enum field \"e\" has no binding",
        ),
        (
            format!("@optional(o)\n{plain} Given a is 1\n Then r is 1\n"),
            "@optional field \"o\" has no binding",
        ),
        (
            format!("@enum(a: x) @int(a)\n{plain} Given a is x\n Then r is 1\n"),
            "declared both @int and @enum",
        ),
        (
            format!("{plain} Given x\n \"\"\"\n {{\"a\": []}}\n \"\"\"\n Then r is 1\n"),
            "always-empty array",
        ),
        (
            format!(
                "@optional(a)\n{plain} Given x\n \"\"\"\n {{\"a\": null}}\n \"\"\"\n Then r is 1\n"
            ),
            "null in every scenario",
        ),
    ] {
        let message = parse_feature(Some("01-f"), &source).expect_err(&source);
        assert!(message.contains(reason), "{source}: {message}");
    }
}
