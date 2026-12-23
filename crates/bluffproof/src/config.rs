use std::collections::BTreeMap;
use std::io::ErrorKind;
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::project_fs::read_settings;

/// Far more than any configuration needs. The hooks read the file on every event.
const MAX_CONFIG: u64 = 1024 * 1024;

#[derive(Default, Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(crate) struct Config {
    /// The version of this format, [`CONFIG_VERSION`] when the file names none.
    pub(crate) version: Option<u32>,
    pub(crate) require_suites: Option<bool>,
    pub(crate) max_parallel_suites: Option<NonZeroU32>,
    /// Files outside the package that its implementation is built from, as patterns from the top
    /// of the repository.
    pub(crate) inputs: Option<Vec<String>>,
    pub(crate) suites: Option<BTreeMap<String, SuiteConfig>>,
    pub(crate) hook: Option<HookConfig>,
    pub(crate) openspec: Option<OpenSpecConfig>,
    pub(crate) protect: Option<ProtectConfig>,
    pub(crate) strength: Option<StrengthConfig>,
}

/// The only version there is.
const CONFIG_VERSION: u32 = 1;

/// Whether `verify` computes the strength score, and what it must reach.
#[derive(Clone, Copy, Default, Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(crate) struct StrengthConfig {
    pub(crate) enabled: Option<bool>,
    pub(crate) min_percent: Option<u8>,
}

impl StrengthConfig {
    fn validate(self) -> Result<(), String> {
        if self.min_percent.is_some_and(|percent| percent > 100) {
            return Err("strength min_percent must be a whole number from 0 to 100".into());
        }
        if self.enabled == Some(false) && self.min_percent.is_some() {
            return Err(
                "strength min_percent needs the score, which `enabled = false` turns off".into(),
            );
        }
        Ok(())
    }
}

/// More files for `check-approved` to protect, as patterns from the top of the repository.
#[derive(Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(crate) struct ProtectConfig {
    pub(crate) paths: Vec<String>,
}

/// A path from the top of the repository, in which `*` and `?` match inside one name and `**`
/// matches any number of directories. A pattern that matches a directory also matches everything
/// in it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PathPattern(String);

impl PathPattern {
    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        let problem = if text.is_empty() {
            "is empty"
        } else if text.starts_with('/') || text.contains(':') {
            "must be relative to the top of the repository"
        } else if text.contains(['\\', '[', ']', '{', '}', '!']) {
            "may use only `*`, `**` and `?`, with `/` between directories"
        } else {
            let parts = || text.strip_suffix('/').unwrap_or(text).split('/');
            if parts().any(|part| part == "..") {
                "must stay inside the repository"
            } else if parts().any(|part| part.is_empty() || part == ".") {
                "must be a plain path, without `.` or empty parts"
            } else if parts().any(|part| part != "**" && part.contains("**")) {
                "must use `**` as a whole directory name"
            } else {
                return Ok(Self(text.strip_suffix('/').unwrap_or(text).into()));
            }
        };
        Err(format!("pattern {text:?} {problem}"))
    }

    pub(crate) fn matches(&self, path: &[u8]) -> bool {
        let pattern: Vec<&[u8]> = self.0.split('/').map(str::as_bytes).collect();
        let path: Vec<&[u8]> = path.split(|&byte| byte == b'/').collect();
        matches_parts(&pattern, &path)
    }

    /// The directories before the first wildcard, or the whole path when there is none.
    pub(crate) fn literal_prefix(&self) -> String {
        self.0
            .split('/')
            .take_while(|part| !part.contains(['*', '?']))
            .collect::<Vec<_>>()
            .join("/")
    }
}

impl std::fmt::Display for PathPattern {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// Whether the pattern matches the path or a directory above it. Each row holds which prefixes of
/// the path the pattern parts so far can match, so many `**` cannot make this slow.
fn matches_parts(pattern: &[&[u8]], path: &[&[u8]]) -> bool {
    let mut row = vec![false; path.len() + 1];
    row[0] = true;
    for part in pattern {
        let mut next = vec![false; path.len() + 1];
        for at in 0..=path.len() {
            next[at] = if *part == b"**" {
                row[at] || (at > 0 && next[at - 1])
            } else {
                at > 0 && row[at - 1] && matches_name(part, path[at - 1])
            };
        }
        row = next;
    }
    row[1..].contains(&true)
}

fn matches_name(pattern: &[u8], name: &[u8]) -> bool {
    let mut row = vec![false; name.len() + 1];
    row[0] = true;
    for &part in pattern {
        let mut next = vec![false; name.len() + 1];
        for at in 0..=name.len() {
            next[at] = if part == b'*' {
                row[at] || (at > 0 && next[at - 1])
            } else {
                at > 0 && row[at - 1] && (part == b'?' || part == name[at - 1])
            };
        }
        row = next;
    }
    row[name.len()]
}

fn parse_patterns(patterns: &[String]) -> Result<Vec<PathPattern>, String> {
    patterns
        .iter()
        .map(|text| PathPattern::parse(text))
        .collect()
}

/// The `OpenSpec` capabilities `compile` and `verify` read, and the changes applied to them.
#[derive(Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(crate) struct OpenSpecConfig {
    root: Option<PathBuf>,
    pub(crate) capabilities: Capabilities,
    #[serde(default)]
    pub(crate) changes: Vec<String>,
}

#[derive(Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(
    untagged,
    expecting = "expected \"all\" or an array of capability paths"
)]
pub(crate) enum Capabilities {
    /// The word `all`.
    All(String),
    Listed(Vec<String>),
}

impl OpenSpecConfig {
    pub(crate) fn root(&self) -> &Path {
        self.root.as_deref().unwrap_or(Path::new("openspec"))
    }

    fn validate(&self) -> Result<(), String> {
        let plain = |path: &Path| {
            path.components().next().is_some()
                && path
                    .components()
                    .all(|part| matches!(part, std::path::Component::Normal(_)))
        };
        if !plain(self.root()) {
            return Err(
                "openspec root must be a directory inside the project, without `..`".into(),
            );
        }
        match &self.capabilities {
            Capabilities::All(word) if word == "all" => {}
            Capabilities::All(_) => {
                return Err("openspec capabilities must be \"all\" or an array".into());
            }
            Capabilities::Listed(ids) if ids.is_empty() => {
                return Err("openspec capabilities is empty; list a capability path, or remove the [openspec] table".into());
            }
            Capabilities::Listed(ids) => {
                for (index, id) in ids.iter().enumerate() {
                    if id.split('/').any(|part| !plain_name(part)) {
                        return Err(format!(
                            "openspec capability {id:?} must be a path under specs/, such as \"identity/user-auth\""
                        ));
                    }
                    if ids[..index].contains(id) {
                        return Err(format!("openspec capability {id:?} is listed twice"));
                    }
                }
            }
        }
        for (index, change) in self.changes.iter().enumerate() {
            if !plain_name(change) || change == "archive" {
                return Err(format!(
                    "openspec change {change:?} must name a directory under changes/"
                ));
            }
            if self.changes[..index].contains(change) {
                return Err(format!("openspec change {change:?} is listed twice"));
            }
        }
        Ok(())
    }
}

/// Refuses a version this binary does not know before the names in it are read, which could be new.
fn check_version(content: &str) -> Result<(), String> {
    #[derive(Deserialize)]
    struct Versioned {
        version: Option<u32>,
    }
    match toml::from_str::<Versioned>(content) {
        Ok(Versioned {
            version: Some(found),
        }) if found != CONFIG_VERSION => Err(format!(
            "version {found} is not supported: this bluffproof reads version {CONFIG_VERSION}"
        )),
        _ => Ok(()),
    }
}

/// One directory name: `OpenSpec` skips the names that start with a dot.
fn plain_name(name: &str) -> bool {
    !name.is_empty() && !name.starts_with('.') && !name.contains(['/', '\\'])
}

#[derive(Default, Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(crate) struct HookConfig {
    pub(crate) unsure: Option<UnsureAction>,
}

/// What the agent hook does with a command it cannot prove safe or unsafe.
#[derive(Clone, Copy, Default, Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub(crate) enum UnsureAction {
    #[default]
    Ask,
    Allow,
}

#[derive(Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(crate) struct SuiteConfig {
    pub(crate) command: Vec<String>,
    pub(crate) cwd: Option<PathBuf>,
    pub(crate) spec: Option<String>,
    pub(crate) env: Option<BTreeMap<String, String>>,
    pub(crate) timeout_seconds: Option<NonZeroU32>,
}

impl Config {
    /// Reads `.bluffproof.toml`, or the file `--config` names. Either has to be a regular file:
    /// a parse error quotes the line it is about, which must not be a line of a file a link
    /// leads to.
    pub(crate) fn load(
        repo_root: &Path,
        explicit: Option<&Path>,
    ) -> Result<Option<(PathBuf, Self)>, String> {
        let path = match explicit {
            Some(path) => std::path::absolute(path)
                .map_err(|err| format!("cannot resolve config {}: {err}", path.display()))?,
            None => repo_root.join(".bluffproof.toml"),
        };
        let content = match read_settings(&path, MAX_CONFIG) {
            Ok(content) => content,
            Err(err) if err.kind() == ErrorKind::NotFound && explicit.is_none() => return Ok(None),
            Err(err) => return Err(format!("cannot read config {}: {err}", path.display())),
        };
        let config = Self::parse(&content)
            .map_err(|err| format!("invalid config {}: {err}", path.display()))?;
        Ok(Some((path, config)))
    }

    pub(crate) fn parse(content: &str) -> Result<Self, String> {
        check_version(content)?;
        let config: Self = toml::from_str(content).map_err(|err| err.to_string())?;
        for (name, suite) in config.suites.iter().flatten() {
            if suite
                .command
                .first()
                .is_none_or(|program| program.trim().is_empty())
            {
                return Err(format!("suite {name:?} must have a non-empty command"));
            }
            if suite.cwd.as_ref().is_some_and(|cwd| {
                cwd.has_root()
                    || cwd
                        .components()
                        .next()
                        .is_some_and(|part| matches!(part, std::path::Component::Prefix(_)))
            }) {
                return Err(format!(
                    "suite {name:?} cwd must be relative to the config directory"
                ));
            }
        }
        if let Some(openspec) = &config.openspec {
            openspec.validate()?;
        }
        config.strength.unwrap_or_default().validate()?;
        config
            .input_patterns()
            .map_err(|err| format!("inputs: {err}"))?;
        config
            .protect_patterns()
            .map_err(|err| format!("protect paths: {err}"))?;
        Ok(config)
    }

    /// The patterns of `inputs`, empty when the package lists none.
    pub(crate) fn input_patterns(&self) -> Result<Vec<PathPattern>, String> {
        parse_patterns(self.inputs.as_deref().unwrap_or_default())
    }

    pub(crate) fn protect_patterns(&self) -> Result<Vec<PathPattern>, String> {
        let paths = self.protect.as_ref().map(|protect| &protect.paths[..]);
        parse_patterns(paths.unwrap_or_default())
    }

    /// The hook's action for commands it cannot model. An unreadable or invalid config keeps
    /// the default, so a broken file never loosens the hook.
    pub(crate) fn hook_unsure_action(repo_root: &Path) -> UnsureAction {
        match Self::load(repo_root, None) {
            Ok(Some((_, config))) => config.hook.and_then(|hook| hook.unsure).unwrap_or_default(),
            _ => UnsureAction::Ask,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;

    #[test]
    fn suite_timeout_requires_positive_whole_seconds() {
        let prefix = "[suites.rust]\ncommand = [\"cargo\", \"test\"]\n";
        assert!(Config::parse(prefix).is_ok());
        assert!(Config::parse(&format!("{prefix}timeout_seconds = 1")).is_ok());
        for invalid in ["0", "-1", "1.5", "\"120\""] {
            assert!(Config::parse(&format!("{prefix}timeout_seconds = {invalid}")).is_err());
        }
    }

    #[test]
    fn max_parallel_suites_requires_a_positive_whole_number() {
        let limit = |text: &str| Config::parse(text).map(|config| config.max_parallel_suites);
        assert_eq!(limit("").expect("default"), None);
        assert_eq!(
            limit("max_parallel_suites = 3").expect("limit"),
            NonZeroU32::new(3)
        );
        for invalid in ["0", "-1", "1.5", "\"2\""] {
            assert!(limit(&format!("max_parallel_suites = {invalid}")).is_err());
        }
    }

    #[test]
    fn a_config_of_another_version_is_refused_before_its_names_are_read() {
        assert!(Config::parse("version = 1\n").is_ok());
        let err = Config::parse("version = 2\nnew_setting = true\n").expect_err("version 2");
        assert!(err.contains("version 2 is not supported"), "{err}");
        assert!(Config::parse("version = \"1\"\n").is_err());
    }

    #[test]
    fn the_strength_threshold_is_a_percentage_of_a_score() {
        let strength = |text: &str| {
            Config::parse(&format!("[strength]\n{text}")).map(|config| config.strength)
        };
        let found = strength("min_percent = 90").expect("a threshold");
        assert_eq!(found.and_then(|found| found.min_percent), Some(90));
        assert!(strength("enabled = false").is_ok());
        for invalid in [
            "min_percent = 101",
            "min_percent = -1",
            "min_percent = 9.5",
            "enabled = false\nmin_percent = 90",
            "minimum = 90",
        ] {
            assert!(strength(invalid).is_err(), "{invalid}");
        }
    }

    #[test]
    fn hook_unsure_accepts_ask_and_allow_only() {
        let allow = Config::parse("[hook]\nunsure = \"allow\"\n").expect("allow parses");
        assert_eq!(
            allow.hook.and_then(|hook| hook.unsure),
            Some(UnsureAction::Allow)
        );
        let ask = Config::parse("[hook]\nunsure = \"ask\"\n").expect("ask parses");
        assert_eq!(
            ask.hook.and_then(|hook| hook.unsure),
            Some(UnsureAction::Ask)
        );
        assert!(Config::parse("[hook]\nunsure = \"deny\"\n").is_err());
        assert!(Config::parse("[hook]\nother = true\n").is_err());
    }

    #[test]
    fn path_patterns_match_names_directories_and_everything_below() {
        for (pattern, path, matches) in [
            ("backend/crates/**", "backend/crates/a/src/lib.rs", true),
            ("backend/crates/**", "backend/cratesx/a", false),
            ("backend/crates", "backend/crates/a/src/lib.rs", true),
            ("backend/crates/", "backend/crates/a", true),
            ("backend/Cargo.lock", "backend/Cargo.lock", true),
            ("backend/Cargo.lock", "Cargo.lock", false),
            ("**/Cargo.toml", "Cargo.toml", true),
            ("**/Cargo.toml", "a/b/Cargo.toml", true),
            ("a/**/z.rs", "a/z.rs", true),
            ("a/**/z.rs", "a/b/c/z.rs", true),
            ("a/*/z.rs", "a/b/c/z.rs", false),
            ("a/*.rs", "a/b.rs", true),
            ("a/*.rs", "a/b.ts", false),
            ("a/?.rs", "a/bc.rs", false),
            ("a/b", "a", false),
            ("A/b", "a/b", false),
        ] {
            let parsed = PathPattern::parse(pattern).expect(pattern);
            assert_eq!(parsed.matches(path.as_bytes()), matches, "{pattern} {path}");
        }
        assert_eq!(
            PathPattern::parse("a/b/*.rs")
                .expect("pattern")
                .literal_prefix(),
            "a/b"
        );
    }

    #[test]
    fn path_patterns_cannot_leave_the_repository() {
        for bad in [
            "",
            "/etc",
            "../x",
            "a/../../x",
            "./a",
            "a//b",
            "a\\\\b",
            "[ab]",
            "!a",
            "a/b**",
            "C:/x",
        ] {
            for table in [
                format!("inputs = [\"{bad}\"]"),
                format!("[protect]\npaths = [\"{bad}\"]"),
            ] {
                let err = Config::parse(&table).expect_err(&table);
                assert!(err.contains("pattern"), "{table}: {err}");
            }
        }
        let config = Config::parse("inputs = [\"a/**\"]\n[protect]\npaths = [\"b.md\"]").unwrap();
        assert_eq!(config.input_patterns().unwrap().len(), 1);
        assert_eq!(config.protect_patterns().unwrap()[0].to_string(), "b.md");
    }

    #[test]
    fn a_config_that_is_a_link_is_refused_without_quoting_its_target() {
        let root = tempfile::tempdir().expect("temp dir");
        let secret = root.path().join("credentials");
        fs::write(&secret, "token = s3cr3t").expect("secret");
        let config = root.path().join(".bluffproof.toml");
        std::os::unix::fs::symlink(&secret, &config).expect("link");
        for explicit in [None, Some(config.as_path())] {
            let err = Config::load(root.path(), explicit).expect_err("a link is refused");
            assert!(err.contains("symbolic link"), "{err}");
            assert!(!err.contains("s3cr3t"), "{err}");
        }
    }

    #[test]
    fn a_config_must_be_a_regular_file_of_reasonable_size() {
        let root = tempfile::tempdir().expect("temp dir");
        let config = root.path().join(".bluffproof.toml");
        fs::create_dir(&config).expect("directory");
        let err = Config::load(root.path(), None).expect_err("a directory is refused");
        assert!(err.contains("not a regular file"), "{err}");
        fs::remove_dir(&config).expect("remove");
        let limit = usize::try_from(MAX_CONFIG).expect("limit");
        fs::write(&config, "#".repeat(limit)).expect("largest config");
        assert!(Config::load(root.path(), None).is_ok());
        fs::write(&config, "#".repeat(limit + 1)).expect("too large");
        let err = Config::load(root.path(), None).expect_err("too large");
        assert!(err.contains("larger than"), "{err}");
    }

    #[test]
    fn an_invalid_config_keeps_the_hook_asking() {
        let root = tempfile::tempdir().expect("temp dir");
        fs::write(
            root.path().join(".bluffproof.toml"),
            "[hook]\nunsure = \"allow\"\nbogus = 1\n",
        )
        .expect("write config");
        assert_eq!(Config::hook_unsure_action(root.path()), UnsureAction::Ask);
        fs::write(
            root.path().join(".bluffproof.toml"),
            "[hook]\nunsure = \"allow\"\n",
        )
        .expect("write config");
        assert_eq!(Config::hook_unsure_action(root.path()), UnsureAction::Allow);
    }
}
