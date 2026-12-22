use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

#[derive(Default, Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(crate) struct Config {
    pub(crate) require_suites: Option<bool>,
    pub(crate) max_parallel_suites: Option<NonZeroU32>,
    pub(crate) suites: Option<BTreeMap<String, SuiteConfig>>,
    pub(crate) hook: Option<HookConfig>,
    pub(crate) openspec: Option<OpenSpecConfig>,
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
    pub(crate) fn load(
        repo_root: &Path,
        explicit: Option<&Path>,
    ) -> Result<Option<(PathBuf, Self)>, String> {
        let path = match explicit {
            Some(path) => std::path::absolute(path)
                .map_err(|err| format!("cannot resolve config {}: {err}", path.display()))?,
            None => repo_root.join(".bluffproof.toml"),
        };
        let content = match fs::read_to_string(&path) {
            Ok(content) => content,
            Err(err) if err.kind() == ErrorKind::NotFound && explicit.is_none() => return Ok(None),
            Err(err) => return Err(format!("cannot read config {}: {err}", path.display())),
        };
        let config = Self::parse(&content)
            .map_err(|err| format!("invalid config {}: {err}", path.display()))?;
        Ok(Some((path, config)))
    }

    pub(crate) fn parse(content: &str) -> Result<Self, String> {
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
        Ok(config)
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
