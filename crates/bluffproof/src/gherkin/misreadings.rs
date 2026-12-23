//! Text that a person reads as a value or a condition either has that meaning or stops with the
//! line and the likely fix. It is never dropped and never turned into another value.

use serde_json::{Value, json};

use super::{Dialect, FeatureSpec, parse_feature, parse_feature_with_dialect};

fn classic(body: &str) -> Result<FeatureSpec, String> {
    parse_feature(None, &format!("Feature: F\n{body}"))
}

fn markdown(body: &str) -> Result<FeatureSpec, String> {
    parse_feature_with_dialect(None, &format!("# Feature: F\n{body}"), Dialect::Markdown)
}

#[track_caller]
fn refused<T: std::fmt::Debug>(result: Result<T, String>, line: usize, parts: &[&str]) {
    let err = result.expect_err("a misreading must be refused");
    assert!(err.starts_with(&format!("line {line}: ")), "{err}");
    for part in parts {
        assert!(err.contains(part), "expected {part:?} in {err}");
    }
}

/// The value `text` has inline and in a table cell, which must agree.
#[track_caller]
fn value(text: &str) -> Value {
    let inline = classic(&format!("Scenario: S\nGiven a is {text}\nThen ok is true"))
        .unwrap_or_else(|err| panic!("{text}: {err}"));
    let cell = text.replace('|', "\\|");
    let table = classic(&format!(
        "Scenario: S\nGiven x\n| field | value |\n| a | {cell} |\nThen ok is true"
    ))
    .unwrap_or_else(|err| panic!("{text}: {err}"));
    assert_eq!(
        inline.scenarios[0].input["a"],
        table.scenarios[0].input["a"]
    );
    inline.scenarios[0].input["a"].clone()
}

#[test]
fn plain_values_keep_their_meaning() {
    for (text, expected) in [
        ("true", json!(true)),
        ("false", json!(false)),
        ("0", json!(0)),
        ("9007199254740991", json!(9_007_199_254_740_991_u64)),
        ("gold", json!("gold")),
        ("read-only", json!("read-only")),
        ("snake_case", json!("snake_case")),
        ("example.com", json!("example.com")),
        ("v1.2", json!("v1.2")),
        ("e5", json!("e5")),
        ("größe", json!("größe")),
        ("\"not true\"", json!("not true")),
        ("\"\"", json!("")),
        ("\"1\"", json!("1")),
        ("\"a, b and c | d # e\"", json!("a, b and c | d # e")),
        ("\"a\\nb \\u200b\"", json!("a\nb \u{200b}")),
        ("\"C:\\\\new\"", json!("C:\\new")),
        ("\"❤️ 👩‍👧 1️⃣ می‌روم\"", json!("❤️ 👩‍👧 1️⃣ می‌روم")),
    ] {
        assert_eq!(value(text), expected, "{text}");
    }
}

/// Bare text and a part of the advice about it.
const MISREAD: &[(&str, &str)] = &[
    ("not true", "write `false`"),
    ("not false", "write `true`"),
    ("not 1", "condition"),
    (">= 5", "condition"),
    ("< 3", "condition"),
    ("= 4", "condition"),
    ("≥ 5", "condition"),
    ("at least 5", "condition"),
    ("less than 5", "condition"),
    ("1 # one", "write `1` and put the comment on its own line"),
    ("bob # one", "write `bob`"),
    ("bob <!-- one -->", "write `bob`"),
    ("[1]", "{\"a\": [1]}"),
    ("[]", "JSON block"),
    ("{}", "JSON block"),
    ("**1**", "write `1`"),
    ("`gold`", "write `gold`"),
    ("~~3~~ 4", "formatting"),
    ("a\\_b", "escapes"),
    ("1 &amp; 2", "escapes"),
    ("'bob'", "straight double quotes"),
    ("“ann”", "straight double quotes"),
    ("«ann»", "straight double quotes"),
    ("True", "write `true`"),
    ("FALSE", "write `false`"),
    ("yes", "write `true`"),
    ("off", "write `false`"),
    ("NULL", "@optional(a)"),
    ("None", "@optional(a)"),
    ("nil", "@optional(a)"),
    ("undefined", "@optional(a)"),
    ("empty", "write `\"\"`"),
    ("NaN", "whole number"),
    ("Infinity", "whole number"),
    ("007", "write `7`"),
    ("00", "write `0`"),
    ("+5", "write `5`"),
    ("1_000", "write `1000`"),
    ("-1_000", "write `-1000`"),
    ("1 000", "write `1000`"),
    ("5 kg", "write `a is 5` and put a unit in the field name"),
    ("5kg", "write `a is 5`"),
    ("10%", "write `a is 10`"),
    ("$7", "write `a is 7`"),
    ("€ 7", "write `a is 7`"),
    ("0x10", "not a whole number"),
    ("1/2", "not a whole number"),
    ("5 or 6", "more than one value"),
    ("1 but b is 2", "separate values with"),
    ("1; b is 2", "separate values with"),
    ("alice@example.com", "not a plain word"),
    ("Bob Smith", "quote it: `\"Bob Smith\"`"),
    ("5.", "write `5`"),
    (".5", "not a whole number"),
    ("2026-01-31", "date"),
    ("12:30:00", "date"),
    ("1.2.3", "version"),
    ("1-2", "not a whole number"),
    ("٣", "digits 0 to 9"),
    ("１２", "digits 0 to 9"),
    ("−5", "write `-5`"),
    ("true.", "write `true`"),
    ("gold.", "write `gold`"),
    ("gold or silver", "more than one value"),
    ("gold/silver", "not a plain word"),
    ("over the limit", "quote it: `\"over the limit\"`"),
    ("tab\there", "more than one word"),
    ("---", "not a plain word"),
    ("1..5", "not a whole number"),
    ("a..b", "not a plain word"),
    ("<x>", "Scenario Outline"),
    ("1\u{200b}", "U+200B"),
    ("gold\u{ad}", "U+00AD"),
    ("a\u{a0}b", "U+00A0"),
    ("\"a\u{a0}b\"", "U+00A0"),
    ("\"gold\u{200b}\"", "U+200B"),
    ("\"gold\u{200d}\"", "U+200D"),
    ("\"bob\" # one", "after its closing quote"),
    ("\"C:\\dir\"", "invalid quoted text"),
];

#[test]
fn bare_text_that_can_be_misread_is_refused_with_the_likely_intention() {
    for (text, advice) in MISREAD {
        let inline = format!("Scenario: S\nGiven a is {text}\nThen ok is true");
        refused(classic(&inline), 3, &[advice]);
        let table =
            format!("Scenario: S\nGiven x\n| field | value |\n| a | {text} |\nThen ok is true");
        refused(classic(&table), 5, &[]);
        let item = format!(
            "## Scenario: S\n- Given x\n  | field | value |\n  | --- | --- |\n  | a | {text} |\n- Then ok is true"
        );
        if !text.contains("<!--") {
            refused(markdown(&item), 6, &[]);
        }
    }
    // A list splits at its comma, and the first part is refused.
    refused(
        classic("Scenario: S\nGiven a is [1, 2]\nThen ok is true"),
        3,
        &["JSON block"],
    );
    // So does a number with thousands separators.
    refused(
        classic("Scenario: S\nGiven a is 1,000\nThen ok is true"),
        3,
        &["key is value"],
    );
    refused(
        classic("Scenario: S\nGiven x\n|field|value|\n| a | 1,000 |\nThen ok is true"),
        5,
        &["write `1000`"],
    );
}

#[test]
fn enum_variants_need_no_quotes_whatever_they_spell() {
    let source = "@enum(answer: yes, no, none, 3d)\nFeature: F\nScenario: A\nGiven answer is yes\nThen ok is true\nScenario: B\nGiven answer is 3d\nThen ok is true\nScenario: C\nGiven answer is none\nThen ok is false";
    let feature = parse_feature(None, source).expect("variants");
    let answers: Vec<_> = feature
        .scenarios
        .iter()
        .map(|scenario| &scenario.input["answer"])
        .collect();
    assert_eq!(answers, ["yes", "3d", "none"]);
}

#[test]
fn a_word_that_names_a_field_is_refused() {
    let source = "Scenario: S\nGiven used is 1 and limit is 2\nThen left is limit";
    refused(classic(source), 4, &["value of the field \"limit\""]);
    let source = "Scenario: S\nGiven used is 1 and limit is 2\nThen left is \"limit\"";
    assert!(classic(source).is_ok());
}

#[test]
fn comparison_operators_are_refused() {
    for step in ["a == 4", "a >= 4", "a != 4", "a is= 4", "a: 4", "a isn't 4"] {
        refused(
            classic(&format!("Scenario: S\nGiven {step}\nThen ok is true")),
            3,
            &[],
        );
    }
}

const OUTLINE: &str = "Scenario Outline: S\nGiven a is <a>\nThen ok is true\nExamples:\n";

#[test]
fn every_examples_column_is_checked_or_labels_the_title() {
    refused(
        classic(&format!("{OUTLINE}| a | ok |\n| 1 | true |\n| 2 | false |")),
        6,
        &["\"ok\"", "use `<ok>` in a Given or Then value"],
    );
    // The second table has its own columns.
    refused(
        classic(&format!(
            "{OUTLINE}| a |\n| 1 |\nExamples:\n| a | b |\n| 1 | 2 |"
        )),
        9,
        &["\"b\""],
    );
    for step in [
        "When we add <b>",
        "Given the <b> parcel\n|field|value|\n|c|1|",
    ] {
        let source = format!(
            "Scenario Outline: S\nGiven a is <a>\n{step}\nThen ok is true\nExamples:\n| a | b |\n| 1 | 2 |"
        );
        let line = source.lines().count();
        refused(
            classic(&source),
            line,
            &["only in text that is not checked"],
        );
    }
    let labelled = classic(
        "Scenario Outline: <case>\nGiven a is <a>\nThen ok is true\nExamples:\n| case | a |\n| the edge, exactly | 1 |",
    )
    .expect("a label column");
    assert_eq!(labelled.scenarios[0].title, "the edge, exactly");
}

#[test]
fn every_header_name_is_a_placeholder() {
    let feature = classic(
        "Scenario Outline: S\nGiven a is <max.a> and c is \"<c/d>\"\nThen b is <größe>\nExamples:\n| max.a | größe | c/d |\n| 1 | 3 | x\\|y |",
    )
    .expect("names with a dot, a slash and letters outside ASCII");
    let scenario = &feature.scenarios[0];
    assert_eq!(scenario.input["a"], 1);
    assert_eq!(scenario.input["c"], "x|y");
    assert_eq!(scenario.output["b"], 3);

    for (step, message) in [
        ("Given b is \"<b.c>\"", "unknown Examples column <b.c>"),
        ("Given b is \"<größe>\"", "unknown Examples column <größe>"),
        ("Given b is \"<A>\"", "unknown Examples column <A>"),
        ("Given b is \"< a >\"", "write `<a>` without spaces"),
        ("When adding <b.c>", "unknown Examples column <b.c>"),
    ] {
        let source = format!(
            "Scenario Outline: S\nGiven a is <a>\n{step}\nThen ok is true\nExamples:\n| a |\n| 1 |"
        );
        refused(classic(&source), 4, &[message]);
    }
    let compared = classic(
        "Scenario Outline: S\nGiven a is <a> and b is \"x <= y -> z\"\nWhen 1 < 2 and 3 > 2\nThen ok is true\nExamples:\n| a |\n| 1 |",
    )
    .expect("comparisons and arrows are text");
    assert_eq!(compared.scenarios[0].input["b"], "x <= y -> z");
}

#[test]
fn a_cell_stays_one_value() {
    let outline = |cell: &str, step: &str| {
        classic(&format!(
            "Scenario Outline: S\nGiven {step}\nThen ok is true\nExamples:\n| a |\n| {cell} |"
        ))
    };
    refused(outline("1 and b is 2", "a is <a>"), 3, &["quote the text"]);
    refused(
        outline("salt and pepper", "a is <a>"),
        3,
        &["quote the text"],
    );
    for (cell, step, expected) in [
        ("x\", b is \"y", "a is \"<a>\"", "x\", b is \"y"),
        ("salt and pepper", "a is \"<a>\"", "salt and pepper"),
        ("\"salt, pepper\"", "a is <a>", "salt, pepper"),
        ("C:\\\\new", "a is \"<a>\"", "C:\\new"),
        ("\"C:\\\\new\"", "a is <a>", "C:\\new"),
    ] {
        let feature = outline(cell, step).unwrap_or_else(|err| panic!("{cell}: {err}"));
        assert_eq!(feature.scenarios[0].input["a"], expected, "{cell}");
    }
    refused(outline("\"x\"", "a is \"<a>\""), 3, &["remove one pair"]);

    let json = |cell: &str, body: &str| {
        classic(&format!(
            "Scenario Outline: S\nGiven x\n\"\"\"\n{body}\n\"\"\"\nThen ok is true\nExamples:\n| a |\n| {cell} |"
        ))
    };
    refused(
        json("1, \"b\": 2", "{\"a\": <a>}"),
        5,
        &["not a JSON value"],
    );
    refused(json("gold", "{\"a\": <a>}"), 5, &["write `\"<a>\"`"]);
    refused(
        json("\"gold\"", "{\"a\": \"<a>\"}"),
        5,
        &["remove one pair"],
    );
    let list = json("[1, 2]", "{\"a\": <a>}").expect("a JSON cell");
    assert_eq!(list.scenarios[0].input["a"], json!([1, 2]));
}

#[test]
fn when_text_and_text_above_values_must_not_hold_values() {
    for (text, lost) in [
        ("a is 5 and c is 7", "a is 5"),
        ("tier is gold", "tier is gold"),
        ("the total is 5", "total is 5"),
        ("retrying with limit=3", "limit=3"),
        ("a is not 5", "a is not 5"),
        ("it is True", "it is True"),
    ] {
        let message = format!("`{lost}` reads as a value");
        let source = format!("Scenario: S\nGiven a is 1\nWhen {text}\nThen b is 2");
        refused(classic(&source), 4, &[&message, "When text is not checked"]);
        let source = format!("## Scenario: S\n- Given a is 1\n- When {text}\n- Then b is 2");
        refused(markdown(&source), 4, &[&message]);
        for values in ["| field | value |\n| d | 7 |", "\"\"\"\n{\"d\": 7}\n\"\"\""] {
            let source = format!("Scenario: S\nGiven {text}\n{values}\nThen b is 2");
            refused(classic(&source), 3, &[&message, "from the table or JSON"]);
        }
    }
    // A placeholder brings its value along.
    refused(
        classic(
            "Scenario Outline: S\nGiven a is <a>\nWhen a is <a>\nThen b is 2\nExamples:\n| a |\n| 1 |",
        ),
        4,
        &["`a is 1`"],
    );
    for text in [
        "it is counted",
        "the request is charged",
        "a 5 kg parcel arrives",
        "evaluated",
    ] {
        let source = format!("Scenario: S\nGiven a is 1\nWhen {text}\nThen b is 2");
        assert!(classic(&source).is_ok(), "{text}");
    }
    assert!(classic("Scenario: S\nGiven the order is:\n|field|value|\n|a|1|\nThen b is 2").is_ok());
}

#[test]
fn a_table_that_lists_things_is_not_fields_and_values() {
    let table = |rows: &str| {
        classic(&format!(
            "Scenario: S\nGiven items\n{rows}\nThen ok is true"
        ))
    };
    refused(
        table("| sku | count |\n| a1 | 3 |\n| b2 | 4 |"),
        4,
        &[
            "| field | value |",
            "{\"items\": [{\"sku\": \"a1\", \"count\": 3}]}",
        ],
    );
    refused(
        table("| key | value |\n| s | 1 |"),
        4,
        &["| field | value |"],
    );
    refused(table("| s | 1 |"), 4, &["| field | value |"]);
    refused(
        table("| sku | count | tag |\n| a1 | 3 | x |"),
        4,
        &["\"tag\": \"x\""],
    );
    refused(table("| field | value |"), 4, &["at least one value"]);
    refused(
        table("| field | value |\n| s | 1 |\n| field | value |\n| t | 1 |"),
        6,
        &["repeats the table header"],
    );
    refused(
        table("| field | value |\n| s | 1 | # note"),
        5,
        &["pipe-delimited"],
    );
    refused(
        markdown(
            "## Scenario: S\n- Given items\n\n| sku | count |\n| a1 | 3 |\n\n- Then ok is true",
        ),
        5,
        &["| field | value |"],
    );
}

#[test]
fn a_second_examples_table_needs_its_own_line() {
    let rows = "| a |\n| x |\n\n| a |\n| y |";
    let source = format!("Scenario Outline: S\nGiven a is <a>\nThen ok is true\nExamples:\n{rows}");
    refused(classic(&source), 9, &["repeats the header"]);
    let source = source.replace("\n\n", "\nExamples: more\n");
    assert_eq!(classic(&source).expect("two tables").scenarios.len(), 2);
}

#[test]
fn conflicting_types_show_both_values_and_both_lines() {
    let two = |first: &str, second: &str| {
        classic(&format!(
            "Scenario: A\nGiven a is 1 and b is {first}\nThen ok is true\nScenario: B\nGiven a is 2 and b is {second}\nThen ok is true"
        ))
    };
    refused(
        two("5", "gold"),
        5,
        &["input.b: inconsistent value types, \"gold\", but 5 on line 2"],
    );
    let json = |body: &str| format!("Given x\n\"\"\"\n{body}\n\"\"\"\nThen ok is true\n");
    let nested = |first: &str, second: &str| {
        classic(&format!(
            "Scenario: A\n{}Scenario: B\n{}",
            json(first),
            json(second)
        ))
    };
    refused(
        nested("{\"p\": {\"q\": 1}}", "{\"p\": {\"q\": true}}"),
        8,
        &["input.p.q", "true, but 1 on line 2"],
    );
    refused(
        nested("{\"p\": [1]}", "{\"p\": [\"x\"]}"),
        8,
        &["[\"x\"], but [1] on line 2"],
    );
    refused(
        nested("{\"p\": 1}", "{\"q\": 1}"),
        8,
        &["mismatched field keys", "on line 2"],
    );
    refused(
        nested("{\"p\": [1, \"x\"]}", "{\"p\": []}"),
        2,
        &["inconsistent value types, \"x\" after [1]"],
    );
    refused(
        classic("Scenario: A\nGiven a is 1\nThen b is 1\nScenario: B\nGiven a is 1\nThen b is 2"),
        5,
        &["contradictory scenario outputs, here and on line 2"],
    );
}

#[test]
fn a_scenario_acts_once() {
    for (tail, line) in [
        ("When it runs again\nThen done is true", 5),
        ("Given z is 3", 5),
    ] {
        let source = format!("Scenario: S\nGiven a is 1\nThen ok is true\n{tail}");
        refused(classic(&source), line, &["second action"]);
    }
}

#[test]
fn text_in_a_scenario_is_never_skipped() {
    for (text, advice) in [
        ("given a is 5", "`Given `"),
        ("GIVEN a is 5", "`Given `"),
        ("Given: a is 5", "`Given `"),
        ("- And a is 5", "`And `"),
        ("Angenommen a ist 1", "expected a step"),
        ("The limit is 5.", "starts with `#`"),
        ("scenario: other", "`Scenario:`"),
        ("@skip", "tags"),
    ] {
        refused(
            classic(&format!(
                "Scenario: S\n{text}\nGiven b is 1\nThen ok is true"
            )),
            3,
            &[advice],
        );
        refused(
            classic(&format!(
                "Scenario: S\nGiven b is 1\n{text}\nThen ok is true"
            )),
            4,
            &[advice],
        );
    }
    assert!(classic("Scenario: S\n# The limit is 5.\nGiven b is 1\nThen ok is true").is_ok());
}

#[test]
fn misspelt_sections_and_other_languages_are_refused() {
    let rest = "\nScenario: S\nGiven b is 1\nThen ok is true";
    for section in ["rule: R", "RULE: R", "Rule : R", "scenario outline: T"] {
        refused(
            classic(&format!("{section}{rest}")),
            2,
            &["write the keyword as"],
        );
        let item = "\n## Scenario: S\n- Given b is 1\n- Then ok is true";
        let heading = markdown(&format!("## {section}{item}"));
        assert!(heading.is_err(), "{section}");
    }
    refused(
        markdown("**Rule: R**\n## Scenario: S\n- Given b is 1\n- Then ok is true"),
        2,
        &["prefix headings with '#'"],
    );
    for section in ["Rule：R", "Rule The limit holds"] {
        refused(classic(&format!("{section}{rest}")), 2, &["`Rule:"]);
    }
    assert!(classic(&format!("Rules of the shop\nA rule: be kind{rest}")).is_ok());
    refused(
        parse_feature(None, "# language: de\nFunktionalität: F"),
        1,
        &["language \"de\" is not supported"],
    );
    assert!(parse_feature(None, &format!("# language: en\nFeature: F{rest}")).is_ok());
}

#[test]
fn tags_below_the_feature_are_refused() {
    refused(
        classic("Rule: R\n@skip @wip\nScenario: S\nGiven b is 1\nThen ok is true"),
        3,
        &["have no effect"],
    );
    for tags in ["@skip", "`@skip` `@wip`"] {
        refused(
            markdown(&format!(
                "## Rule: R\n\n{tags}\n\n### Scenario: S\n- Given b is 1\n- Then ok is true"
            )),
            4,
            &["have no effect"],
        );
    }
}

#[test]
fn line_ends_and_spacing_do_not_change_a_feature() {
    let source = "Feature: F\n  Scenario: S\n    Given a is 1 and b is gold\n    But c is \"x\"\n    * d is 4\n    Then x\n      \"\"\"json\n      {\"ok\": true}\n      \"\"\"\n";
    let expected = parse_feature(None, source).expect("plain");
    for variant in [
        source.replace('\n', "\r\n"),
        format!("\u{feff}{source}"),
        source.replace("    ", "\t"),
        source.replace(" and ", "  and  "),
        source.replace("a is 1", "a  is  1"),
        source.replace("a is 1", "a = 1"),
        source.replace("a is 1", "a=1"),
        source.replace("a is 1", "a\u{a0}is 1"),
        source.replace("is gold", "is gold\u{a0}"),
    ] {
        let feature =
            parse_feature(None, &variant).unwrap_or_else(|err| panic!("{variant}: {err}"));
        assert_eq!(feature.scenarios[0].input, expected.scenarios[0].input);
        assert_eq!(feature.scenarios[0].output, expected.scenarios[0].output);
    }
    for hidden in ['\r', '\u{b}', '\u{c}', '\u{85}', '\u{2028}', '\u{2029}'] {
        let source = source.replace(
            "    But",
            &format!("    # note{hidden}Given z is 1\n    But"),
        );
        refused(parse_feature(None, &source), 4, &["does not end a line"]);
    }
}

#[test]
fn a_refused_list_is_shown_whole() {
    for (text, shown) in [
        ("a is [1, 2]", "`[1, 2]`"),
        ("a is [1, 2] and b is 3", "`[1, 2]`"),
        ("a is [1, 2", "`[1`"),
    ] {
        let error = classic(&format!("Scenario: S\nGiven {text}\nThen ok is true"))
            .expect_err("a list in a step");
        assert!(error.contains(&format!("has the value {shown}")), "{error}");
    }
}
