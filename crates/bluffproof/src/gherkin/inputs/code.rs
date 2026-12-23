//! Numbers and short texts from the production code that a parity adapter reaches. A branch on a
//! value that no rule names, such as `if minutes == 777`, is found when that value is an input.
//!
//! They only add inputs. A file that cannot be read is skipped, and nothing here fails a run.

mod files;
mod tokens;

use std::collections::BTreeSet;
use std::path::Path;

use serde::{Deserialize, Serialize};

use self::files::Sources;
use self::tokens::Token;
use super::super::harness::{adapter_source, existing_active_languages, path};
use super::super::{FeatureSpec, MAX_SAFE_INT};
use super::Constants;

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
    /// Constants used, without those that the feature or the model has too.
    pub(crate) numbers: usize,
    pub(crate) texts: usize,
    /// Constants left out because of the limit.
    pub(crate) left_out: usize,
    /// Files read, the adapters among them.
    pub(crate) files: usize,
    /// Files that could not be read, such as links.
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
    /// `known`.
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
        let mut numbers = Nearest::new(known.nats.clone(), MAX_NUMBERS);
        let mut texts = Nearest::new(known.strings.clone(), MAX_TEXTS);
        for language in existing_active_languages(root, feature) {
            let test = path(root, feature, language);
            let test = test.strip_prefix(root).unwrap_or(&test);
            let Some(source) = self.0.text(test) else {
                report.skipped_files += 1;
                continue;
            };
            let adapter = adapter_source(&source, language);
            let reached = self.0.reach(test, &adapter, language);
            report.files += reached.files.len();
            report.skipped_files += reached.skipped;
            for tokens in &reached.files {
                collect(tokens, &mut numbers, &mut texts);
            }
        }
        report.numbers = numbers.kept.len();
        report.texts = texts.kept.len();
        report.left_out = numbers.left_out + texts.left_out;
        let found = Constants {
            nats: numbers.kept,
            strings: texts.kept,
        };
        (found, report)
    }
}

/// The first values up to a limit, without the known ones.
struct Nearest<T> {
    seen: BTreeSet<T>,
    kept: BTreeSet<T>,
    limit: usize,
    left_out: usize,
}

impl<T: Ord + Clone> Nearest<T> {
    fn new(known: BTreeSet<T>, limit: usize) -> Self {
        Self {
            seen: known,
            kept: BTreeSet::new(),
            limit,
            left_out: 0,
        }
    }

    fn add(&mut self, value: T) {
        if !self.seen.insert(value.clone()) {
            return;
        }
        if self.kept.len() < self.limit {
            self.kept.insert(value);
        } else {
            self.left_out += 1;
        }
    }
}

/// Adds the literals in `tokens`, and the products of numbers such as `24 * 60 * 60`.
fn collect(tokens: &[Token], numbers: &mut Nearest<u64>, texts: &mut Nearest<String>) {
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
                numbers.add(*number);
                if let Some((value, _)) = product {
                    numbers.add(value);
                }
            }
            Token::Text(text) if text.chars().nth(MAX_TEXT).is_none() => texts.add(text.clone()),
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
        assert_eq!((report.files, report.skipped_files), (7, 0));
        assert_eq!((report.numbers, report.texts), (8, 1));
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
        assert_eq!((report.files, report.skipped_files), (4, 0));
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
        assert_eq!((report.numbers, report.left_out), (100, 101));
    }
}
