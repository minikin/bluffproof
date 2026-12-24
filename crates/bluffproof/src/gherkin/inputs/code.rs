//! Numbers and short texts from the production code that a parity adapter reaches. A branch on a
//! value that no rule names, such as `if minutes == 777`, is found when that value is an input.
//!
//! They only add inputs. A file that cannot be read is skipped, and nothing here fails a run.

mod crates;
mod files;
mod tokens;

use std::collections::BTreeSet;
use std::path::Path;

use serde::{Deserialize, Serialize};

use self::files::Sources;
use self::tokens::Token;
use super::super::harness::{adapter_source, existing_active_languages, path};
use super::super::machine::sequences::REPEATS;
use super::super::{FeatureSpec, MAX_SAFE_INT};
use super::Constants;
use super::guided::{Planted, fits};
use crate::verify::InitLanguage;

/// The most constants of one feature. Those closest to the adapter come first.
const MAX_NUMBERS: usize = 100;
const MAX_TEXTS: usize = 50;
/// The length in characters of the longest text that counts as a constant.
const MAX_TEXT: usize = 64;

/// What `verify` read from the code for one feature.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct CodeConstants {
    /// The spec module.
    pub(crate) spec: String,
    /// Constants that are in an input, without those that the feature or the model has too.
    pub(crate) numbers: usize,
    pub(crate) texts: usize,
    /// Constants that are in no input because of a limit.
    pub(crate) left_out: usize,
    /// Constants that a limit kept from some fields or scenarios.
    pub(crate) partly_tried: usize,
    /// Constants for which a limit did the same to a number next to them.
    pub(crate) near_partly_tried: usize,
    /// Constants that no field can hold, such as the names of the fields in the adapter.
    pub(crate) fit_no_field: usize,
    /// Texts that are too long to count as a constant, when a field can hold a text.
    pub(crate) long_texts: usize,
    /// Files read, the adapters among them.
    pub(crate) files: usize,
    /// Files that were not read, such as links and those past a limit.
    pub(crate) skipped_files: usize,
    /// Inputs that no other source gave.
    pub(crate) inputs: usize,
}

pub(super) struct CodeReader(Sources);

impl CodeReader {
    pub(super) fn new(root: &Path) -> Self {
        Self(Sources::new(root))
    }

    /// The constants in the code behind the generated tests of `feature`, without those in
    /// `known`. The report does not say yet which of them became inputs.
    pub(super) fn read(
        &mut self,
        root: &Path,
        feature: &FeatureSpec,
        known: &Constants,
    ) -> (Constants, CodeConstants) {
        let mut report = CodeConstants {
            spec: feature.module.clone(),
            ..CodeConstants::default()
        };
        let groups = feature.input_groups();
        let mut numbers = Nearest::new(known.nats.clone(), MAX_NUMBERS, |nat| {
            (groups.iter()).any(|fields| fits(fields, Planted::Number(*nat)))
                || feature.machine.is_some() && REPEATS.contains(nat)
        });
        let mut near = Literals::default();
        let mut others = Literals::default();
        let mut texts = Nearest::new(known.strings.clone(), MAX_TEXTS, |text: &String| {
            (groups.iter()).any(|fields| fits(fields, Planted::Text(text)))
        });
        let languages = existing_active_languages(root, feature);
        // The packages behind a Go test are not looked up.
        for language in (languages.into_iter()).filter(|language| *language != InitLanguage::Go) {
            let test = path(root, feature, language);
            let test = test.strip_prefix(root).unwrap_or(&test);
            let Some(source) = self.0.text(test) else {
                report.skipped_files += 1;
                continue;
            };
            let adapter = adapter_source(&source, language);
            let reached = self
                .0
                .reach(test, &adapter, language, &mut |tokens, other| {
                    collect(tokens, if other { &mut others } else { &mut near });
                });
            report.files += reached.files;
            report.skipped_files += reached.skipped;
        }
        // What an import names comes first, in every language.
        for found in [near, others] {
            for number in found.numbers {
                numbers.add(number, false);
            }
            for text in found.texts {
                let long = text.chars().nth(MAX_TEXT).is_some();
                texts.add(text, long);
            }
        }
        report.left_out = numbers.left_out + texts.left_out;
        report.fit_no_field = numbers.unfit + texts.unfit;
        report.long_texts = texts.long;
        let found = Constants {
            nats: numbers.kept,
            strings: texts.kept,
        };
        (found, report)
    }
}

/// The first values up to a limit that a field can hold, without the known ones.
struct Nearest<T, F> {
    seen: BTreeSet<T>,
    kept: BTreeSet<T>,
    limit: usize,
    fits: F,
    left_out: usize,
    unfit: usize,
    long: usize,
}

impl<T: Ord + Clone, F: Fn(&T) -> bool> Nearest<T, F> {
    fn new(known: BTreeSet<T>, limit: usize, fits: F) -> Self {
        Self {
            seen: known,
            kept: BTreeSet::new(),
            limit,
            fits,
            left_out: 0,
            unfit: 0,
            long: 0,
        }
    }

    fn add(&mut self, value: T, long: bool) {
        if !self.seen.insert(value.clone()) {
            return;
        }
        if !(self.fits)(&value) {
            self.unfit += 1;
        } else if long {
            self.long += 1;
        } else if self.kept.len() < self.limit {
            self.kept.insert(value);
        } else {
            self.left_out += 1;
        }
    }
}

/// Literals in the order of the files.
#[derive(Default)]
struct Literals {
    numbers: Vec<u64>,
    texts: Vec<String>,
}

/// Adds the literals in `tokens`, and the products of numbers such as `24 * 60 * 60`.
fn collect(tokens: &[Token], found: &mut Literals) {
    // The product so far, and whether a `*` after it asks for the next factor.
    let mut product: Option<(u64, bool)> = None;
    for token in tokens {
        product = match (token, product) {
            (Token::Number(number), Some((before, true))) => {
                let value = before.checked_mul(*number);
                value
                    .filter(|value| *value <= MAX_SAFE_INT)
                    .map(|value| (value, false))
            }
            (Token::Number(number), _) => Some((*number, false)),
            (Token::Mark('*'), Some((value, false))) => Some((value, true)),
            _ => None,
        };
        match token {
            Token::Number(number) => {
                found.numbers.push(*number);
                if let Some((value, _)) = product {
                    found.numbers.push(value);
                }
            }
            Token::Text(text) => found.texts.push(text.clone()),
            _ => {}
        }
    }
}

#[cfg(test)]
#[cfg(unix)]
mod tests {
    use std::fs;
    use std::os::unix::fs::symlink;

    use super::*;
    use crate::gherkin::parse_feature;

    fn project(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("project");
        for (path, source) in files {
            write(dir.path(), path, source);
        }
        dir
    }

    fn write(root: &Path, path: &str, source: &str) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("directory");
        fs::write(path, source).expect("source");
    }

    fn read(root: &Path, known: &Constants) -> (Constants, CodeConstants) {
        let source = "Feature: Fee\n  Scenario: One\n    Given total is 1 and plan is free\n    Then fee is 0\n";
        let feature = parse_feature(Some("01-fee"), source).expect("feature");
        CodeReader::new(root).read(root, &feature, known)
    }

    fn numbers(root: &Path) -> Vec<u64> {
        read(root, &Constants::default())
            .0
            .nats
            .into_iter()
            .collect()
    }

    #[test]
    fn python_imports_are_followed_in_the_project_only() {
        let dir = project(&[
            (
                "tests/test_01_fee_oracle.py",
                "import os, app.fee as fee\nfrom app import (rates, missing)\nfrom .near import x\nLIMIT = 11\n",
            ),
            ("src/app/__init__.py", "A = 12"),
            (
                "src/app/fee.py",
                "from ..other import y\nfrom . import deep\nB = 13",
            ),
            ("src/app/rates.py", "from ....outside import z\nC = 60 * 24"),
            ("src/app/deep.py", "D = 'gold'"),
            ("src/other.py", "E = 14"),
            ("src/unused.py", "F = 99"),
            ("tests/near.py", "G = 15"),
        ]);
        let (found, report) = read(dir.path(), &Constants::default());
        let numbers: Vec<_> = found.nats.into_iter().collect();
        assert_eq!(numbers, [11, 12, 13, 14, 15, 24, 60, 1440]);
        assert_eq!(found.strings, BTreeSet::from(["gold".to_owned()]));
        // One import leaves the project.
        assert_eq!((report.files, report.skipped_files), (7, 1));
    }

    #[test]
    fn typescript_imports_are_followed_in_the_project_only() {
        let dir = project(&[
            (
                "tests/01_fee.oracle.test.ts",
                "import { fee } from '../src/fee.js';\nimport x from 'package';\nexport * from './near';\n",
            ),
            (
                "src/fee.ts",
                "const deep = require('./deep');\nexport const A = 21;",
            ),
            (
                "src/deep/index.js",
                "import('../../../outside.ts'); module.exports = 22n;",
            ),
            (
                "tests/near.tsx",
                "export const B = <p title=\"23\">don't</p>;\nconst C = 24;",
            ),
            ("package/index.ts", "99"),
        ]);
        let (found, report) = read(dir.path(), &Constants::default());
        assert_eq!(found.nats, BTreeSet::from([21, 22, 24]));
        // One import leaves the project.
        assert_eq!((report.files, report.skipped_files), (4, 1));
        assert!(found.strings.contains("23"));
    }

    #[test]
    fn rust_modules_of_the_project_and_its_path_dependencies_are_followed() {
        let dir = project(&[
            (
                "Cargo.toml",
                "[package]\nname = \"my-shop\"\n[dependencies]\nserde = \"1\"\nrates = { path = \"crates/rates\" }\nfar = { path = \"../far\" }\n",
            ),
            (
                "tests/01_fee_oracle.rs",
                "use my_shop::{fee::{self, total}, Other};\nfn f() { rates::table::one(); far::x(); serde::y(); }",
            ),
            (
                "src/lib.rs",
                "mod fee; pub use outer::Other; mod outer; const A: u8 = 31;",
            ),
            (
                "src/fee.rs",
                "use super::outer::inner::deep; const B: u8 = 32;",
            ),
            ("src/outer/mod.rs", "pub mod inner; const C: u8 = 33;"),
            (
                "src/outer/inner.rs",
                "use crate::last::item; const D: u8 = 34;",
            ),
            ("src/last.rs", "const E: u8 = 35;"),
            ("src/unused.rs", "const F: u8 = 99;"),
            (
                "crates/rates/Cargo.toml",
                "[package]\nname = \"rates\"\n[lib]\npath = \"main.rs\"\n",
            ),
            ("crates/rates/main.rs", "pub mod table; const G: u8 = 36;"),
            ("crates/rates/table.rs", "const H: u8 = 37;"),
        ]);
        let found = numbers(dir.path());
        for number in [32, 33, 34, 35, 37] {
            assert!(found.contains(&number), "{number}: {found:?}");
        }
        assert!(!found.contains(&99), "{found:?}");
    }

    #[test]
    fn shared_and_transitive_path_dependencies_are_followed_in_the_project_only() {
        let library = |name: &str, dependencies: &str| {
            format!("[package]\nname = \"{name}\"\n[dependencies]\n{dependencies}")
        };
        let own = library("shop", "rates.workspace = true\nfar.workspace = true\n")
            + "[target.'cfg(unix)'.dependencies]\nunix = { path = \"unix\" }\n\
               [workspace.dependencies]\nrates = { path = \"crates/rates\" }\n\
               far = { path = \"../far\" }\ndeep = { path = \"crates/deep\", package = \"other-name\" }\n";
        let rates = library(
            "rates",
            "deep = { workspace = true }\nshop = { path = \"../..\" }\nout = { path = \"../../../out\" }\n",
        );
        let deep = library("other-name", "");
        let dir = project(&[
            ("Cargo.toml", &own),
            (
                "tests/01_fee_oracle.rs",
                "fn f() { rates::fee(); far::x(); unix::x(); deep::hidden(); }",
            ),
            ("crates/rates/Cargo.toml", &rates),
            (
                "crates/rates/src/lib.rs",
                "fn fee() { deep::table::one(); out::x() } const A: u8 = 51;",
            ),
            ("crates/deep/Cargo.toml", &deep),
            ("crates/deep/src/lib.rs", "pub mod table;"),
            (
                "crates/deep/src/table.rs",
                "use crate::last; const B: u8 = 52;",
            ),
            ("crates/deep/src/last.rs", "const C: u8 = 53;"),
            ("unix/Cargo.toml", &library("unix", "")),
            ("unix/src/lib.rs", "const D: u8 = 54;"),
        ]);
        assert_eq!(numbers(dir.path()), [51, 52, 53, 54]);
    }

    /// Each of these took minutes or gigabytes, or would without a limit.
    #[test]
    fn large_and_strange_sources_take_bounded_time() {
        let start = std::time::Instant::now();
        let long = |part: &str| part.repeat(500_000 / part.len());
        let python = format!(
            "from {}a import {}\n",
            "a.".repeat(100_000),
            "b, ".repeat(100_000)
        );
        let alias = long("import a as import, ");
        let from = long("from.");
        let many: Vec<_> = (0..100).map(|file| format!("import big{file}\n")).collect();
        let many = many.concat();
        let adapter = format!("import long, alias, chain\n{many}X = 41\n");
        let mut files = vec![
            ("tests/test_01_fee_oracle.py".to_owned(), adapter),
            ("long.py".into(), python),
            ("alias.py".into(), alias),
            ("chain.py".into(), from),
            ("Cargo.toml".into(), "[package]\nname = \"shop\"\n".into()),
            (
                "tests/01_fee_oracle.rs".into(),
                format!(
                    "use shop::{}a; use shop::{{{}}}; const A: u8 = 42;",
                    "a::".repeat(50_000),
                    "b::c, ".repeat(30_000)
                ),
            ),
            ("src/lib.rs".into(), "const B: u8 = 43;".into()),
        ];
        files.extend((0..100).map(|file| (format!("big{file}.py"), long("1 a "))));
        let files: Vec<_> = files
            .iter()
            .map(|(path, text)| (&**path, &**text))
            .collect();
        let dir = project(&files);
        let (found, report) = read(dir.path(), &Constants::default());
        for number in [41, 42, 43] {
            assert!(found.nats.contains(&number), "{number}");
        }
        // Files that no limit let through are counted.
        assert!(report.files < 10 && report.skipped_files > 90, "{report:?}");
        assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());
    }

    #[test]
    fn constants_that_no_field_can_hold_take_no_place_and_are_counted_apart() {
        let long = "x".repeat(65);
        let keys: Vec<_> = (0..60).map(|key| format!("'key{key}'")).collect();
        let source = format!("K = [{}, '{long}']\nX = 777\n", keys.join(", "));
        let dir = project(&[("tests/test_01_fee_oracle.py", &source)]);
        let count = |feature: &str| {
            let feature = parse_feature(Some("01-fee"), feature).expect("feature");
            let read =
                CodeReader::new(dir.path()).read(dir.path(), &feature, &Constants::default());
            let report = read.1;
            (report.left_out, report.fit_no_field, report.long_texts)
        };
        let numbers = "Feature: Fee\n  Scenario: One\n    Given total is 1\n    Then fee is 0\n";
        assert_eq!(count(numbers), (0, 61, 0));
        assert_eq!(count(&numbers.replace("is 1", "is a")), (10, 1, 1));
        let small = format!("@range(total, 0..9)\n{numbers}");
        assert_eq!(count(&small), (0, 62, 0));
    }

    #[test]
    fn rust_modules_that_no_path_names_are_read_last() {
        let many: Vec<_> = (0..100)
            .map(|number| format!("{} ", 5000 + number))
            .collect();
        let dir = project(&[
            (
                "Cargo.toml",
                "[package]\nname = \"shop\"\n[dependencies]\nrates = { path = \"rates\" }\n",
            ),
            (
                "tests/01_fee_oracle.rs",
                "mod helper; use shop::fee::deep::P; const A: u8 = 1;",
            ),
            ("tests/helper.rs", "const B: u8 = 2;"),
            (
                "src/lib.rs",
                "mod imp; mod fee; mod inline { fn f() { if a {} } mod leaf; } pub use rates; use {fee::x, far};",
            ),
            ("src/imp.rs", "impl crate::P { fn f() -> u64 { 777 } }"),
            ("src/fee.rs", "mod deep; const C: u8 = 3;"),
            ("src/fee/deep.rs", "const D: u8 = 4;"),
            ("src/inline/leaf.rs", "const E: u8 = 5;"),
            ("src/unused.rs", "const F: u8 = 99;"),
            ("rates/Cargo.toml", "[package]\nname = \"rates\"\n"),
            ("rates/src/lib.rs", "const G: u8 = 6;"),
        ]);
        let (found, report) = read(dir.path(), &Constants::default());
        assert_eq!(found.nats, BTreeSet::from([1, 2, 3, 4, 5, 6, 777]));
        assert_eq!((report.files, report.skipped_files), (8, 0));

        // A module that nothing names takes no place from the closer code of another language.
        write(dir.path(), "src/imp.rs", &many.concat());
        write(dir.path(), "tests/test_01_fee_oracle.py", "import near");
        write(dir.path(), "src/near.py", "X = 888");
        assert!(numbers(dir.path()).contains(&888));

        // Files that are declared and not found are counted, and so is what `include!` names.
        write(
            dir.path(),
            "src/imp.rs",
            "#[path = \"x.rs\"] mod other; include!(\"y.rs\");",
        );
        assert_eq!(read(dir.path(), &Constants::default()).1.skipped_files, 2);
    }

    #[test]
    fn imports_and_dependencies_past_a_limit_are_counted() {
        let skipped = |files: &[(&str, &str)]| {
            let dir = project(files);
            let (found, report) = read(dir.path(), &Constants::default());
            (found.nats.contains(&777), report.skipped_files)
        };
        let test = "tests/test_01_fee_oracle.py";
        let fee = ("src/fee.py", "X = 777");
        let same = format!("import {}os\nimport fee", "os, ".repeat(6_000));
        assert_eq!(skipped(&[(test, &same), fee]), (true, 0));
        let names: Vec<_> = (0..6_000).map(|name| format!("a{name}, ")).collect();
        let other = format!("import {}os\nimport fee", names.concat());
        let (found, count) = skipped(&[(test, &other), fee]);
        assert!(!found && count > 5_000, "{count}");
        let deep = format!("import {}b", "a.".repeat(40));
        assert_eq!(skipped(&[(test, &deep)]), (false, 1));
        assert_eq!(skipped(&[(test, "from ...far import x, y")]), (false, 1));

        let script = "tests/01_fee.oracle.test.ts";
        assert_eq!(
            skipped(&[(script, "import a from '../../far'; import b from './gone'")]),
            (false, 2)
        );

        let rust = "tests/01_fee_oracle.rs";
        let path = format!("use shop::{}b;", "a::".repeat(40));
        let own = "[package]\nname = \"shop\"\n";
        let lib = ("src/lib.rs", "");
        assert_eq!(
            skipped(&[("Cargo.toml", own), (rust, &path), lib]),
            (false, 1)
        );
        let names: Vec<_> = (0..70).map(|index| format!("d{index:02}")).collect();
        let mut manifest = format!("{own}[dependencies]\nfar = {{ path = \"../far\" }}\n");
        for name in &names {
            manifest += &["\n", name, " = { path = \"", name, "\" }"].concat();
        }
        let manifests: Vec<_> = names
            .iter()
            .map(|name| {
                (
                    format!("{name}/Cargo.toml"),
                    format!("[package]\nname = \"{name}\"\n"),
                )
            })
            .collect();
        let mut files = vec![("Cargo.toml", &*manifest), (rust, "use shop::x;"), lib];
        files.extend(manifests.iter().map(|(path, text)| (&**path, &**text)));
        // The manifest of the project is the first of the 64.
        assert_eq!(skipped(&files), (false, 8));
    }

    /// The first file took minutes when each `mod` looked at every open brace.
    #[test]
    fn many_declared_modules_take_bounded_time() {
        let start = std::time::Instant::now();
        let nested = "mod a {".repeat(20_000) + &"mod x;".repeat(50_000);
        let nearly = "mod a {".repeat(31) + &"mod x;".repeat(70_000);
        for source in [
            "{".repeat(240_000) + &"mod x;".repeat(40_000),
            nested,
            nearly,
        ] {
            let dir = project(&[
                ("Cargo.toml", "[package]\nname = \"shop\"\n"),
                ("tests/01_fee_oracle.rs", "use shop::f;"),
                ("src/lib.rs", &format!("const A: u8 = 77; {source}")),
            ]);
            let (found, report) = read(dir.path(), &Constants::default());
            assert_eq!(found.nats, BTreeSet::from([77]));
            assert!(report.skipped_files > 0, "{report:?}");
        }
        assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());
    }

    #[test]
    fn rust_files_that_lead_to_each_other_are_read_once() {
        let dir = project(&[
            (
                "Cargo.toml",
                "[package]\nname = \"shop\"\n[dependencies]\nrates = { path = \"rates\" }\n",
            ),
            (
                "tests/01_fee_oracle.rs",
                "extern crate shop; use shop::a::P;",
            ),
            (
                "src/lib.rs",
                "mod lib; mod a; pub use shop; pub use rates; extern crate rates as r; const A: u8 = 71;",
            ),
            (
                "src/a.rs",
                "#[path = \"a.rs\"] mod again; pub use crate::a; use super::a::again; const B: u8 = 72;",
            ),
            (
                "rates/Cargo.toml",
                "[package]\nname = \"rates\"\n[dependencies]\nshop = { path = \"..\" }\n",
            ),
            (
                "rates/src/lib.rs",
                "pub use shop; pub use rates; extern crate shop as s; const C: u8 = 73;",
            ),
        ]);
        let (found, report) = read(dir.path(), &Constants::default());
        assert_eq!(found.nats, BTreeSet::from([71, 72, 73]));
        // The test and three files. The module with a `#[path]` is not followed.
        assert_eq!((report.files, report.skipped_files), (4, 1));
    }

    #[test]
    fn a_dependency_behind_a_link_is_counted() {
        let library = "[package]\nname = \"rates\"\n";
        let dir = project(&[
            (
                "Cargo.toml",
                "[package]\nname = \"shop\"\n[dependencies]\nrates = { path = \"rates\" }\n",
            ),
            ("tests/01_fee_oracle.rs", "use rates::f;"),
            ("real/Cargo.toml", library),
            ("real/src/lib.rs", "const A: u8 = 77;"),
        ]);
        symlink("real", dir.path().join("rates")).expect("link");
        let (found, report) = read(dir.path(), &Constants::default());
        assert_eq!((found.nats.len(), report.skipped_files), (0, 1));
    }

    #[test]
    fn links_and_unreadable_files_are_skipped_and_counted() {
        let outside = project(&[("secret.py", "A = 666"), ("package/deep.py", "B = 667")]);
        let dir = project(&[(
            "tests/test_01_fee_oracle.py",
            "import linked, binary, huge, folder.deep, package.deep\nX = 41\n",
        )]);
        let root = dir.path();
        symlink(outside.path().join("secret.py"), root.join("linked.py")).expect("link");
        symlink(outside.path().join("package"), root.join("package")).expect("link");
        fs::write(root.join("binary.py"), b"C = 42\xff").expect("bytes");
        write(root, "huge.py", &"D = 43\n".repeat(100_000));
        fs::create_dir_all(root.join("folder/deep.py")).expect("directory");
        let (found, report) = read(root, &Constants::default());
        assert_eq!(found.nats, BTreeSet::from([41]));
        assert_eq!(report.files, 1);
        assert!(report.skipped_files >= 4, "{report:?}");

        // The generated test can be a link too.
        let test = root.join("tests/test_01_fee_oracle.py");
        fs::remove_file(&test).expect("remove test");
        symlink(outside.path().join("secret.py"), &test).expect("link");
        assert_eq!(numbers(root), [0; 0]);
    }

    #[test]
    fn the_closest_constants_win_and_known_ones_do_not_count() {
        let far: Vec<_> = (1000..1200).map(|number| number.to_string()).collect();
        let far = far.join("\n");
        let dir = project(&[
            ("tests/test_01_fee_oracle.py", "import far\nX = 5 + 9000\n"),
            ("far.py", &far),
        ]);
        let known = Constants {
            nats: BTreeSet::from([5]),
            strings: BTreeSet::new(),
        };
        let (found, report) = read(dir.path(), &known);
        assert_eq!(found.nats.len(), MAX_NUMBERS);
        assert!(found.nats.contains(&9000) && !found.nats.contains(&5));
        assert_eq!(report.left_out, 101);
    }
}
