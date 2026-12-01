use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

#[derive(Default, Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(crate) struct Config {
    pub(crate) require_suites: Option<bool>,
    pub(crate) suites: Option<BTreeMap<String, SuiteConfig>>,
}

#[derive(Deserialize, Serialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(crate) struct SuiteConfig {
    pub(crate) command: Vec<String>,
    pub(crate) cwd: Option<PathBuf>,
    pub(crate) spec: Option<String>,
    pub(crate) env: Option<BTreeMap<String, String>>,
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
        Ok(config)
    }
}
