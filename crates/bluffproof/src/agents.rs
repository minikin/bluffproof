mod lifecycle;

pub(crate) use lifecycle::{Agent, Event, run_hook};

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde_json::{Value, json};

use crate::config::Config;
use crate::gherkin::compiler::{read_optional, write_if_changed};
use crate::verify::create_dir_all_for;

const BEGIN: &str = "<!-- BEGIN BLUFFPROOF -->";
const END: &str = "<!-- END BLUFFPROOF -->";
const RULES: &str = "\
- Get human approval before changing an existing feature in `specs/`.
- Run `bluffproof compile` after changing a feature. Edit the model and proofs outside the generated regions.
- Prove each rule as a property of the model. Remove every `sorry` and run `bluffproof verify --proof-only`.
- Connect the parity harness to the production implementation and run `bluffproof verify --require-suites`.
";
const SKILL_HEADER: &str = "\
---
name: bluffproof
description: Compile Gherkin specs, prove the Lean model, and verify implementation parity.
---
";
const SKILL_BODY: &str = "\
Use this workflow when adding or changing verified behavior in a repository managed by Bluffproof.

### 1. Keep specifications human-owned

- Ask for explicit approval before editing an existing `.feature.md` or `.feature` file under `specs/`. Creating a new file under `specs/` is allowed without extra approval.
- Use Markdown with Gherkin in `.feature.md` files. Write sections as headings, put steps in a bullet list, and wrap tags in backticks. Use tables or JSON code fences for attachments.
- Use classic Gherkin in `.feature` files. Attach inputs and outputs with `Given` and `Then` clauses, DataTables, or JSON DocStrings (`\"\"\"json`). In both formats, put `@slug(<slug>)` or `@enum(<field>: a, b)` tags above the feature heading.
- Keep integers non-negative within `0 .. 9007199254740991`, and use `camelCase` keys.

### 2. Compile Lean scaffolding and parity harnesses

Run the compiler from the repository root after adding or updating a feature file.

```bash
bluffproof compile
```

Never edit `formal/Specs/OracleWire.lean` or lines inside `-- BEGIN GENERATED ... -- END GENERATED` blocks in `formal/Specs/*.lean`. Regenerate them with `bluffproof compile`.

### 3. Implement the Lean model and prove every rule

Edit only `def evaluate` and the `theorem` section of `formal/Specs/<SpecName>.lean`:

1. Write a total `evaluate` function without `partial`, `sorry`, `admit`, `axiom`, `native_decide`, or `set_option`.
2. Replace every `sorry` stub with a non-vacuous theorem about `evaluate` for each `Rule:` in the feature file.
3. Re-run `bluffproof compile` if you add public theorems so `formal/Specs/<SpecName>Check.lean` includes them in `#print axioms`.
4. Run `bluffproof verify --proof-only` until Forbidden Scan, Spec Discovery, Lake Build, Kernel Check, and Axiom Audit pass.

### 4. Wire parity tests and verify before stopping

1. Connect the generated test under `tests/` (`proptest`, `fast-check`, or `hypothesis`) to your production implementation, keeping the Lean oracle as the expected side across 1,000 or more generated inputs and wire-rejection checks.
2. Run `bluffproof verify --require-suites` after your final edit so `formal/.lake/bluffproof-verified.json` records a fresh passing verification stamp.
3. When a counterexample appears, fix the implementation divergence rather than relaxing the oracle or tests, or ask the user before revising `specs/`.
";
const WRAPPER: &str = include_str!("agents/hook.sh");
pub(crate) const WRAPPER_PATH: &str = ".agents/hooks/bluffproof-hook.sh";
const STAMP: &str = "formal/.lake/bluffproof-verified.json";
static NEXT_STAMP: AtomicUsize = AtomicUsize::new(0);
const STAMP_SCHEMA: u64 = 1;
const SESSION: &str = "formal/.lake/bluffproof-sessions.json";
const SESSION_LOCK: &str = "formal/.lake/bluffproof-sessions.lock";

pub(crate) fn run_agents(root: &Path, check: bool) -> i32 {
    if let Err(message) = install(root, check) {
        eprintln!("error: {message}");
        return 1;
    }
    0
}

pub(crate) fn install(root: &Path, check: bool) -> Result<(), String> {
    let installation = plan_install(root)?;
    if check {
        installation.check(root)
    } else {
        installation.apply()
    }
}

pub(crate) struct Installation {
    files: Vec<(PathBuf, bool, String)>,
    wrapper: PathBuf,
    executable: bool,
}

pub(crate) fn plan_install(root: &Path) -> Result<Installation, String> {
    let docs = [
        ("AGENTS.md", "", "Bluffproof rules"),
        ("CLAUDE.md", "", "Bluffproof rules"),
        ("GEMINI.md", "", "Bluffproof rules"),
        (".claude/rules/bluffproof.md", "", "Bluffproof rules"),
        (
            ".agents/skills/bluffproof/SKILL.md",
            SKILL_HEADER,
            "Verify with Bluffproof",
        ),
        (
            ".claude/skills/bluffproof/SKILL.md",
            SKILL_HEADER,
            "Verify with Bluffproof",
        ),
    ];
    let mut files = Vec::new();
    for (name, header, title) in docs {
        let path = root.join(name);
        let source = read_optional(&path)?;
        let pointer = if name == "CLAUDE.md" {
            "See `.claude/rules/bluffproof.md` for the project rules.\n\n"
        } else {
            ""
        };
        let body = if name.ends_with("SKILL.md") {
            SKILL_BODY
        } else {
            RULES
        };
        let managed = format!("{BEGIN}\n\n## {title}\n\n{pointer}{body}\n{END}");
        let updated = merge_markdown(source.as_deref(), header, &managed)
            .map_err(|message| format!("{name}: {message}"))?;
        files.push((path, source.as_deref() != Some(&updated), updated));
    }
    for (name, agent) in [
        (".claude/settings.json", Agent::Claude),
        (".codex/hooks.json", Agent::Codex),
        (".agents/hooks.json", Agent::Antigravity),
    ] {
        let path = root.join(name);
        let source = read_optional(&path)?;
        let mut settings: Value = match source {
            Some(source) => {
                serde_json::from_str(&source).map_err(|err| format!("{name}: {err}"))?
            }
            None => json!({}),
        };
        let changed =
            merge_hooks(&mut settings, agent).map_err(|message| format!("{name}: {message}"))?;
        let updated = serde_json::to_string_pretty(&settings).map_err(|err| err.to_string())?;
        files.push((path, changed, format!("{updated}\n")));
    }

    let wrapper = root.join(WRAPPER_PATH);
    let wrapper_changed = read_optional(&wrapper)?.as_deref() != Some(WRAPPER);
    let executable = is_executable(&wrapper);
    files.push((wrapper.clone(), wrapper_changed, WRAPPER.into()));
    Ok(Installation {
        files,
        wrapper,
        executable,
    })
}

impl Installation {
    fn check(&self, root: &Path) -> Result<(), String> {
        let mut differences: Vec<_> = self
            .files
            .iter()
            .filter(|(_, changed, _)| *changed)
            .map(|(path, _, _)| {
                format!(
                    "{} is missing or out of date",
                    path.strip_prefix(root).unwrap_or(path).display()
                )
            })
            .collect();
        if self.wrapper.is_file() && !self.executable {
            differences.push(format!("{WRAPPER_PATH} is not executable"));
        }
        if differences.is_empty() {
            return Ok(());
        }
        Err(format!(
            "{}\nRun `bluffproof agents`.",
            differences.join("\n")
        ))
    }
    pub(crate) fn write_targets(&self) -> impl Iterator<Item = (&Path, &str)> {
        self.files
            .iter()
            .filter(|(_, changed, _)| *changed)
            .map(|(path, _, content)| (path.as_path(), content.as_str()))
    }

    pub(crate) fn wrapper_chmod_target(&self) -> Option<&Path> {
        (!self.executable).then_some(self.wrapper.as_path())
    }

    pub(crate) fn apply(self) -> Result<(), String> {
        for (path, changed, content) in self.files {
            if changed {
                write_if_changed(&path, &content)?;
            }
        }
        #[cfg(unix)]
        if !self.executable {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&self.wrapper, fs::Permissions::from_mode(0o755)).map_err(
                |err| format!("setting permissions on {}: {err}", self.wrapper.display()),
            )?;
        }
        Ok(())
    }
}

fn merge_markdown(source: Option<&str>, header: &str, managed: &str) -> Result<String, String> {
    let Some(source) = source else {
        return Ok(format!("{header}{managed}\n"));
    };
    match (
        source.match_indices(BEGIN).collect::<Vec<_>>().as_slice(),
        source.match_indices(END).collect::<Vec<_>>().as_slice(),
    ) {
        ([], []) => {
            let separator = if source.is_empty() || source.ends_with("\n\n") {
                ""
            } else if source.ends_with('\n') {
                "\n"
            } else {
                "\n\n"
            };
            Ok(format!("{source}{separator}{managed}\n"))
        }
        ([(begin, _)], [(end, _)]) if begin < end => Ok(format!(
            "{}{managed}{}",
            &source[..*begin],
            &source[end + END.len()..]
        )),
        _ => Err("expected a single ordered pair of Bluffproof markers".into()),
    }
}

fn is_executable(path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        path.metadata()
            .is_ok_and(|meta| meta.permissions().mode() & 0o111 != 0)
    }
    #[cfg(not(unix))]
    path.is_file()
}

fn merge_hooks(settings: &mut Value, agent: Agent) -> Result<bool, String> {
    let root = settings
        .as_object_mut()
        .ok_or("hook settings must be an object")?;
    let key = if agent == Agent::Antigravity {
        "bluffproof"
    } else {
        "hooks"
    };
    let hooks = root
        .entry(key)
        .or_insert_with(|| json!({}))
        .as_object_mut()
        .ok_or_else(|| format!("{key} must be an object"))?;
    let mut changed = false;
    for (event, matcher) in [
        (
            "PreToolUse",
            match agent {
                Agent::Claude => Some("Edit|Write|MultiEdit|Bash"),
                Agent::Codex => Some("^(Bash|apply_patch)$"),
                Agent::Antigravity => Some("edit_file|write_file|run_command"),
            },
        ),
        (
            "PostToolUse",
            match agent {
                Agent::Claude => Some("Edit|Write|MultiEdit"),
                Agent::Codex => Some("^(Bash|apply_patch)$"),
                Agent::Antigravity => Some("edit_file|write_file"),
            },
        ),
        ("SessionStart", None),
        ("Stop", None),
    ] {
        let invocation = match agent {
            Agent::Claude => format!("\"$CLAUDE_PROJECT_DIR\"/{WRAPPER_PATH} claude {event}"),
            Agent::Codex => format!(
                "sh -c 'd=$PWD; while [ \"$d\" != / ] && [ ! -f \"$d/{WRAPPER_PATH}\" ]; do d=$(dirname \"$d\"); done; if [ -x \"$d/{WRAPPER_PATH}\" ]; then exec \"$d/{WRAPPER_PATH}\" codex {event}; else cat >/dev/null 2>&1 || true; printf \"{{}}\\n\"; fi'"
            ),
            Agent::Antigravity => format!("./hooks/bluffproof-hook.sh antigravity {event}"),
        };
        let entries = hooks
            .entry(event)
            .or_insert_with(|| json!([]))
            .as_array_mut()
            .ok_or_else(|| format!("{key}.{event} must be an array"))?;
        let hook = json!({"type": "command", "command": invocation});
        changed |= merge_hook_entries(
            entries,
            matcher,
            &hook,
            agent == Agent::Antigravity && matcher.is_none(),
        )?;
    }
    Ok(changed)
}

fn merge_hook_entries(
    entries: &mut Vec<Value>,
    matcher: Option<&str>,
    hook: &Value,
    flat: bool,
) -> Result<bool, String> {
    let mut updated = Vec::new();
    for entry in entries.iter() {
        if let Some(hooks) = entry.get("hooks") {
            let hooks = hooks
                .as_array()
                .ok_or("hook group requires a hooks array")?;
            let kept: Vec<_> = hooks
                .iter()
                .filter(|hook| !is_managed_hook(hook))
                .cloned()
                .collect();
            if flat {
                updated.extend(kept);
            } else if !kept.is_empty() || hooks.is_empty() {
                let mut group = entry.clone();
                group["hooks"] = json!(kept);
                updated.push(group);
            }
        } else if !is_managed_hook(entry) {
            if flat {
                updated.push(entry.clone());
            } else {
                updated.push(json!({"hooks": [entry]}));
            }
        }
    }
    if flat {
        updated.push(hook.clone());
    } else if let Some(group) = updated
        .iter_mut()
        .find(|entry| entry["matcher"].as_str() == matcher)
    {
        group["hooks"]
            .as_array_mut()
            .ok_or("hook group requires a hooks array")?
            .push(hook.clone());
    } else {
        let mut group = json!({"hooks": [hook]});
        if let Some(matcher) = matcher {
            group["matcher"] = json!(matcher);
        }
        updated.push(group);
    }
    if *entries == updated {
        return Ok(false);
    }
    *entries = updated;
    Ok(true)
}

fn is_managed_hook(hook: &Value) -> bool {
    hook["type"] == "command"
        && hook["command"]
            .as_str()
            .is_some_and(|command| command.contains("bluffproof-hook.sh"))
}

fn ignored_entry(name: &std::ffi::OsStr) -> bool {
    matches!(
        name.to_str(),
        Some(
            ".lake"
                | "target"
                | ".git"
                | ".jj"
                | "__pycache__"
                | ".pytest_cache"
                | ".hypothesis"
                | "node_modules"
                | ".venv"
                | ".elan"
                | ".claude"
                | ".codex"
                | ".agents"
                | "README.md"
                | "CONTRIBUTING.md"
                | "AGENTS.md"
                | "CLAUDE.md"
                | "GEMINI.md"
                | "LICENSE"
        )
    )
}

pub(crate) fn ignored_path(path: &Path) -> bool {
    path.starts_with("docs")
        || path
            .components()
            .any(|part| ignored_entry(part.as_os_str()))
}

fn paths(
    base: &Path,
    path: &Path,
    ancestors: &mut BTreeSet<PathBuf>,
    out: &mut BTreeMap<PathBuf, bool>,
    include: &impl Fn(&Path) -> bool,
) -> Result<(), String> {
    let metadata = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(()),
        Err(err) => return Err(format!("reading {}: {err}", path.display())),
    };
    let symlink = metadata.is_symlink();
    if metadata.is_file() || symlink {
        out.insert(path.to_path_buf(), symlink);
    }
    if !metadata.is_dir() && !symlink {
        return Ok(());
    }
    let canonical = match fs::canonicalize(path) {
        Ok(target) if target.is_dir() => target,
        Ok(_) => return Ok(()),
        Err(err) if symlink && err.kind() != ErrorKind::PermissionDenied => return Ok(()),
        Err(err) => return Err(format!("resolving {}: {err}", path.display())),
    };
    if ancestors.insert(canonical.clone()) {
        for entry in
            fs::read_dir(path).map_err(|err| format!("reading {}: {err}", path.display()))?
        {
            let entry = entry.map_err(|err| err.to_string())?;
            let entry = entry.path();
            if include(entry.strip_prefix(base).unwrap_or(&entry)) {
                paths(base, &entry, ancestors, out, include)?;
            }
        }
        ancestors.remove(&canonical);
    }
    Ok(())
}

pub(crate) fn input_paths(
    root: &Path,
    config_path: Option<&Path>,
) -> Result<BTreeSet<PathBuf>, String> {
    let mut inputs = BTreeSet::from([root.to_path_buf()]);
    let loaded = match Config::load(root, config_path) {
        Ok(config) => config,
        Err(_) if config_path.is_none() => None,
        Err(err) => return Err(err),
    };
    if let Some((path, config)) = loaded {
        let config_dir = path.parent().unwrap_or(root);
        if !path.starts_with(root) {
            inputs.insert(path.clone());
        }
        for (_, suite) in config.suites.into_iter().flatten() {
            let cwd = suite
                .cwd
                .map_or_else(|| config_dir.to_path_buf(), |cwd| config_dir.join(cwd));
            let program = Path::new(&suite.command[0]);
            let command_path =
                (program.file_name() != Some(program.as_os_str())).then(|| cwd.join(program));
            for path in std::iter::once(cwd).chain(command_path) {
                let target = path
                    .parent()
                    .and_then(crate::verify::canonical_target)
                    .zip(path.file_name())
                    .map_or_else(
                        || crate::verify::canonical_target(&path).unwrap_or_else(|| path.clone()),
                        |(parent, name)| parent.join(name),
                    );
                if !target.starts_with(root) {
                    inputs.insert(target);
                }
            }
        }
    }
    Ok(inputs)
}

fn input_files(
    root: &Path,
    config_path: Option<&Path>,
    include: &impl Fn(&Path) -> bool,
) -> Result<BTreeMap<PathBuf, bool>, String> {
    let mut files = BTreeMap::new();
    for path in input_paths(root, config_path)? {
        paths(&path, &path, &mut BTreeSet::new(), &mut files, include)?;
    }
    Ok(files)
}

fn fingerprint_input(relative: &Path) -> bool {
    !ignored_path(relative)
}

fn regular_input_path(file: &Path, symlink: bool) -> Result<Option<PathBuf>, String> {
    if !symlink {
        return Ok(Some(file.to_path_buf()));
    }
    match fs::canonicalize(file) {
        Ok(target) if target.is_file() => Ok(Some(target)),
        Ok(_) => Ok(None),
        Err(err) if err.kind() != ErrorKind::PermissionDenied => Ok(None),
        Err(err) => Err(format!("resolving {}: {err}", file.display())),
    }
}

#[derive(Default)]
struct InputIdentities {
    targets: BTreeMap<PathBuf, bool>,
    #[cfg(unix)]
    inodes: BTreeMap<(u64, u64), PathBuf>,
}

impl InputIdentities {
    fn collect(files: BTreeMap<PathBuf, bool>) -> Result<Self, String> {
        let mut identities = Self::default();
        for (file, symlink) in files {
            let Some(path) = regular_input_path(&file, symlink)? else {
                continue;
            };
            let target = fs::canonicalize(&path)
                .map_err(|err| format!("resolving {}: {err}", path.display()))?;
            *identities.targets.entry(target.clone()).or_default() |= file != target;
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt as _;
                let meta = fs::metadata(&target)
                    .map_err(|err| format!("reading metadata for {}: {err}", target.display()))?;
                identities
                    .inodes
                    .entry((meta.dev(), meta.ino()))
                    .or_insert(file);
            }
        }
        Ok(identities)
    }
}

pub(crate) struct ReportInputAliases {
    fingerprinted: InputIdentities,
    protected: InputIdentities,
}

impl ReportInputAliases {
    pub(crate) fn contains_alias(&self, path: &Path, metadata: &fs::Metadata) -> bool {
        if self.protected.targets.contains_key(path)
            || self.fingerprinted.targets.get(path) == Some(&true)
        {
            return true;
        }
        // A direct fingerprint entry can be an established report. Other origins are aliases.
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            let inode = (metadata.dev(), metadata.ino());
            self.protected.inodes.contains_key(&inode)
                || self
                    .fingerprinted
                    .inodes
                    .get(&inode)
                    .is_some_and(|origin| origin != path)
        }
        #[cfg(not(unix))]
        {
            let _ = metadata;
            false
        }
    }
}

pub(crate) fn report_input_aliases(
    root: &Path,
    config_path: Option<&Path>,
    protected: &impl Fn(&Path) -> bool,
) -> Result<ReportInputAliases, String> {
    let mut protected_files = input_files(root, config_path, &|relative| {
        protected(relative)
            && !relative.starts_with("formal/.lake")
            && !relative.components().any(|part| {
                matches!(
                    part.as_os_str().to_str(),
                    Some(".elan" | ".venv" | "node_modules" | ".git" | ".jj")
                )
            })
    })?;
    let binaries = ["bluffproof-oracle", "spec-oracle"].map(|name| {
        format!(
            "formal/.lake/build/bin/{name}{}",
            std::env::consts::EXE_SUFFIX
        )
    });
    let records = [
        STAMP,
        SESSION,
        SESSION_LOCK,
        "formal/.lake/bluffproof-session.json",
    ]
    .into_iter()
    .chain(binaries.iter().map(String::as_str));
    for record in records {
        let path = root.join(record);
        paths(
            &path,
            &path,
            &mut BTreeSet::new(),
            &mut protected_files,
            &|_| false,
        )?;
    }
    Ok(ReportInputAliases {
        fingerprinted: InputIdentities::collect(input_files(
            root,
            config_path,
            &fingerprint_input,
        )?)?,
        protected: InputIdentities::collect(protected_files)?,
    })
}

pub(crate) fn fingerprint(root: &Path) -> Result<String, String> {
    fingerprint_with(root, None, &[], None)
}

/// What Lake writes to the output directories of a custom `buildDir`, as paths relative to the
/// project root. Each `lake build` rewrites these files, so the snapshots and the stamp leave them
/// out. A file is left out only when Lake accounts for it: a module artifact whose module has a
/// source, an executable or native library the configuration declares, or the `.hash`, `.trace`
/// or `.rsp` record of one of those. Any other file in those directories stays an input, even
/// when it is named like an artifact.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct LakeOutputs {
    pub(crate) lean_lib_dir: PathBuf,
    pub(crate) ir_dir: PathBuf,
    /// The directories Lake resolves module names in: the package `srcDir` and each target's.
    pub(crate) source_roots: Vec<PathBuf>,
    /// Executables, native libraries and precompiled module libraries, by exact path.
    pub(crate) files: Vec<PathBuf>,
}

/// The module artifacts Lake 4 writes to `leanLibDir` and `irDir`, after
/// `Lake/Config/Module.lean`.
const LEAN_LIB_ARTIFACTS: &[&str] = &[
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ilean",
    ".ir",
    ".ir.sig",
    ".trace",
    ".ir.trace",
];
const IR_ARTIFACTS: &[&str] = &[
    ".c",
    ".c.o.export",
    ".c.o.noexport",
    ".bc",
    ".bc.o",
    ".setup.json",
    ".irsetup.json",
    ".ltar",
];
/// The records Lake keeps beside an artifact it builds.
const BUILD_RECORDS: &[&str] = &[".hash", ".trace", ".rsp"];

impl LakeOutputs {
    /// Whether Lake accounts for `relative`, a path below `root`.
    fn accounts(&self, root: &Path, relative: &Path) -> bool {
        let Some(name) = relative.to_str() else {
            return false;
        };
        let records = BUILD_RECORDS
            .iter()
            .filter_map(|record| name.strip_suffix(record));
        std::iter::once(name).chain(records).any(|artifact| {
            let artifact = Path::new(artifact);
            self.files.iter().any(|file| file == artifact)
                || [
                    (&self.lean_lib_dir, LEAN_LIB_ARTIFACTS),
                    (&self.ir_dir, IR_ARTIFACTS),
                ]
                .into_iter()
                .any(|(dir, kinds)| {
                    artifact
                        .strip_prefix(dir)
                        .ok()
                        .and_then(Path::to_str)
                        .is_some_and(|module| {
                            kinds
                                .iter()
                                .filter_map(|kind| module.strip_suffix(kind))
                                .any(|stem| self.has_source(root, stem))
                        })
                })
        })
    }

    /// Whether a source root holds `<stem>.lean`, the module Lake builds the artifact from.
    fn has_source(&self, root: &Path, stem: &str) -> bool {
        let stem = Path::new(stem);
        stem.components().next().is_some()
            && stem
                .components()
                .all(|part| matches!(part, std::path::Component::Normal(_)))
            && self.source_roots.iter().any(|dir| {
                let mut source = root.join(dir).join(stem).into_os_string();
                source.push(".lean");
                Path::new(&source).is_file()
            })
    }
}

/// The input fingerprint, leaving out each file in `excluded` and every file under an excluded
/// directory, and the files Lake accounts for in `lake_outputs`.
pub(crate) fn fingerprint_with(
    root: &Path,
    config_path: Option<&Path>,
    excluded: &[PathBuf],
    lake_outputs: Option<&LakeOutputs>,
) -> Result<String, String> {
    let canonical =
        fs::canonicalize(root).map_err(|err| format!("resolving {}: {err}", root.display()))?;
    let root = canonical.as_path();
    let resolve = |paths: &[PathBuf]| {
        paths
            .iter()
            .map(|path| {
                let absolute = std::path::absolute(path).map_err(|err| err.to_string())?;
                Ok::<_, String>(crate::verify::canonical_target(&absolute).unwrap_or(absolute))
            })
            .collect::<Result<BTreeSet<_>, _>>()
    };
    let excluded = resolve(excluded)?;
    let built = |path: &Path| {
        lake_outputs.is_some_and(|outputs| {
            path.strip_prefix(root)
                .is_ok_and(|relative| outputs.accounts(root, relative))
        })
    };
    let skipped = |file: &Path| {
        let target = fs::canonicalize(file).ok();
        [Some(file), target.as_deref()]
            .into_iter()
            .flatten()
            .any(|path| excluded.iter().any(|dir| path.starts_with(dir)) || built(path))
    };
    let files = input_files(root, config_path, &fingerprint_input)?;
    let mut hash = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d_u128;
    let mut feed = |bytes: &[u8]| {
        for byte in (bytes.len() as u64).to_le_bytes().iter().chain(bytes) {
            hash ^= u128::from(*byte);
            hash = hash.wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013b);
        }
    };
    for (file, symlink) in files {
        if !(excluded.is_empty() && lake_outputs.is_none()) && skipped(&file) {
            continue;
        }
        let label = file.strip_prefix(root).unwrap_or(&file);
        let optional_config = config_path.is_none() && label == Path::new(".bluffproof.toml");
        feed(label.as_os_str().as_encoded_bytes());
        feed(&[u8::from(symlink)]);
        if symlink {
            let target = fs::read_link(&file)
                .map_err(|err| format!("reading link {}: {err}", file.display()))?;
            feed(target.as_os_str().as_encoded_bytes());
        }
        if let Some(path) = regular_input_path(&file, symlink)? {
            let meta = fs::metadata(&path)
                .map_err(|err| format!("reading metadata for {}: {err}", path.display()))?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt as _;
                feed(&[(meta.permissions().mode() & 0o111) as u8]);
            }
            #[cfg(not(unix))]
            {
                let _ = meta;
                feed(&[0]);
            }
            match fs::read(&path) {
                Ok(data) => feed(&data),
                Err(_) if optional_config => feed(&[]),
                Err(err) => return Err(format!("reading {}: {err}", path.display())),
            }
        }
    }
    Ok(format!("fnv128:{hash:032x}"))
}

#[derive(serde::Deserialize, serde::Serialize)]
struct SessionBaselines {
    schema_version: u64,
    sessions: BTreeMap<String, String>,
}

fn read_sessions(root: &Path) -> Result<SessionBaselines, String> {
    let path = root.join(SESSION);
    let Some(source) = read_optional(&path)? else {
        return Ok(SessionBaselines {
            schema_version: STAMP_SCHEMA,
            sessions: BTreeMap::new(),
        });
    };
    let baselines: SessionBaselines = serde_json::from_str(&source)
        .map_err(|err| format!("reading {}: {err}", path.display()))?;
    if baselines.schema_version != STAMP_SCHEMA {
        return Err(format!(
            "unsupported session baseline schema in {}",
            path.display()
        ));
    }
    Ok(baselines)
}

struct SessionLock(PathBuf);

impl SessionLock {
    fn acquire(root: &Path) -> Result<Self, String> {
        let path = root.join(SESSION_LOCK);
        create_dir_all_for(&path)?;
        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(err) if err.kind() == ErrorKind::AlreadyExists && Instant::now() < deadline => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(err) => return Err(format!("locking {}: {err}", path.display())),
            }
        }
    }
}

impl Drop for SessionLock {
    fn drop(&mut self) {
        let _ = fs::remove_dir(&self.0);
    }
}

fn write_session(root: &Path, key: &str, source: Option<&str>) -> Result<(), String> {
    let current = fingerprint(root)?;
    let _lock = SessionLock::acquire(root)?;
    let mut baselines = read_sessions(root)?;
    if baselines.sessions.contains_key(key)
        && !(source == Some("startup")
            && stamp_matches(root, crate::verify::parity_suites_exist(root)))
    {
        return Ok(());
    }
    baselines.sessions.insert(key.to_owned(), current);
    let record = serde_json::to_value(baselines).map_err(|err| err.to_string())?;
    write_record(&root.join(SESSION), &record)
}

fn session_baseline(root: &Path, key: &str) -> Result<Option<String>, String> {
    Ok(read_sessions(root)?.sessions.remove(key))
}

pub(crate) struct PreparedStamp {
    staged: StagedRecord,
    proof_only: bool,
    complete: bool,
    timestamp: u64,
}

pub(crate) fn prepare_stamp(
    root: &Path,
    proof_only: bool,
    complete: bool,
) -> Result<PreparedStamp, String> {
    let path = root.join(STAMP);
    if path.is_dir() {
        return Err(format!(
            "verification stamp destination is a directory: {}",
            path.display()
        ));
    }
    let timestamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|err| err.to_string())?
        .as_secs();
    Ok(PreparedStamp {
        staged: StagedRecord::new(path)?,
        proof_only,
        complete,
        timestamp,
    })
}

impl PreparedStamp {
    /// Writes the stamp for `fingerprint`, the inputs without the files Lake accounts for in
    /// `lake_outputs`. The stamp records `lake_outputs` so the Stop hook leaves out the same files.
    pub(crate) fn persist(
        self,
        root: &Path,
        config_path: Option<&Path>,
        lake_outputs: Option<&LakeOutputs>,
        fingerprint: &str,
    ) -> Result<(), String> {
        let current = fingerprint_with(root, config_path, &[], lake_outputs)?;
        if current != fingerprint {
            return Err(
                "verification inputs changed during verification. Run `bluffproof verify` again."
                    .into(),
            );
        }
        if !self.complete && stamp_matches(root, false) {
            return Ok(());
        }
        let mut record = json!({
            "schema_version": STAMP_SCHEMA,
            "timestamp": self.timestamp,
            "mode": if self.proof_only { "proof_only" } else { "require_suites" },
            "fingerprint": fingerprint,
            "complete": self.complete,
        });
        if let Some(outputs) = lake_outputs {
            record[LAKE_OUTPUTS] = StampLakeOutputs::record(root, outputs)?;
        }
        self.staged.persist(format!("{record}\n").as_bytes())
    }
}

struct StagedRecord {
    file: fs::File,
    paths: RecordPaths,
}

struct RecordPaths {
    destination: PathBuf,
    temporary: PathBuf,
}

impl Drop for RecordPaths {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.temporary);
    }
}

impl StagedRecord {
    fn new(destination: PathBuf) -> Result<Self, String> {
        let temporary = destination.with_extension(format!(
            "tmp-{}-{}",
            std::process::id(),
            NEXT_STAMP.fetch_add(1, Ordering::Relaxed)
        ));
        create_dir_all_for(&temporary)?;
        let file = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&temporary)
            .map_err(|err| format!("staging {}: {err}", destination.display()))?;
        let staged = Self {
            paths: RecordPaths {
                destination,
                temporary,
            },
            file,
        };
        let destination = &staged.paths.destination;
        if let Ok(metadata) = fs::symlink_metadata(destination)
            && metadata.is_file()
        {
            staged
                .file
                .set_permissions(metadata.permissions())
                .map_err(|err| {
                    format!("preserving permissions of {}: {err}", destination.display())
                })?;
        }
        Ok(staged)
    }

    fn persist(self, contents: &[u8]) -> Result<(), String> {
        let Self { paths, mut file } = self;
        let result = file.write_all(contents);
        drop(file);
        result
            .and_then(|()| fs::rename(&paths.temporary, &paths.destination))
            .map_err(|err| format!("writing {}: {err}", paths.destination.display()))
    }
}

pub(crate) fn write_atomic(path: &Path, contents: &[u8]) -> Result<(), String> {
    StagedRecord::new(path.to_path_buf())?.persist(contents)
}

fn write_record(path: &Path, record: &Value) -> Result<(), String> {
    write_atomic(path, format!("{record}\n").as_bytes())
}

/// The stamp field recording the `LakeOutputs` of a custom `buildDir`. Lake rewrites the files
/// they account for on every build, so the fingerprint leaves those files out.
const LAKE_OUTPUTS: &str = "lake_outputs";

#[derive(serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct StampLakeOutputs {
    lean_lib_dir: String,
    ir_dir: String,
    source_roots: Vec<String>,
    files: Vec<String>,
}

impl StampLakeOutputs {
    fn record(root: &Path, outputs: &LakeOutputs) -> Result<Value, String> {
        let text = |path: &PathBuf| {
            path.to_str()
                .filter(|_| {
                    path.components()
                        .all(|part| matches!(part, std::path::Component::Normal(_)))
                })
                .map(str::to_owned)
                .ok_or_else(|| {
                    format!(
                        "cannot record the Lake output path {} in the verification stamp: it is not a UTF-8 path inside {}",
                        path.display(),
                        root.display()
                    )
                })
        };
        let texts = |paths: &[PathBuf]| paths.iter().map(text).collect::<Result<Vec<_>, _>>();
        let record = Self {
            lean_lib_dir: text(&outputs.lean_lib_dir)?,
            ir_dir: text(&outputs.ir_dir)?,
            source_roots: texts(&outputs.source_roots)?,
            files: texts(&outputs.files)?,
        };
        serde_json::to_value(record).map_err(|err| err.to_string())
    }

    /// The recorded outputs, or `None` when a path is not a plain relative path in `formal/`,
    /// where Lake reads and writes, so a stamp can leave out only files below `formal/`. Outputs
    /// and their directories must be strictly below it.
    fn outputs(self) -> Option<LakeOutputs> {
        let path = |text: &str, below: bool| {
            let path = Path::new(text);
            let inside = path.starts_with("formal")
                && (!below || path.components().count() > 1)
                && path
                    .components()
                    .all(|part| matches!(part, std::path::Component::Normal(_)));
            inside.then(|| path.to_path_buf())
        };
        let paths = |texts: &[String], below: bool| {
            texts
                .iter()
                .map(|text| path(text, below))
                .collect::<Option<Vec<_>>>()
        };
        Some(LakeOutputs {
            lean_lib_dir: path(&self.lean_lib_dir, true)?,
            ir_dir: path(&self.ir_dir, true)?,
            source_roots: paths(&self.source_roots, false)?,
            files: paths(&self.files, true)?,
        })
    }
}

/// The current fingerprint without the files Lake accounts for under the `LakeOutputs` a stamp
/// records, or `None` when that record is malformed.
fn stamp_fingerprint(root: &Path, stamp: &Value) -> Option<String> {
    let outputs = match stamp.get(LAKE_OUTPUTS) {
        None => None,
        Some(entry) => Some(
            serde_json::from_value::<StampLakeOutputs>(entry.clone())
                .ok()?
                .outputs()?,
        ),
    };
    fingerprint_with(root, None, &[], outputs.as_ref()).ok()
}

fn stamp_matches(root: &Path, require_suites: bool) -> bool {
    let Some(stamp) = fs::read(root.join(STAMP))
        .ok()
        .and_then(|bytes| serde_json::from_slice::<Value>(&bytes).ok())
    else {
        return false;
    };
    let current = stamp_fingerprint(root, &stamp);
    stamp["schema_version"].as_u64() == Some(STAMP_SCHEMA)
        && (!require_suites || stamp["mode"] == "require_suites")
        && stamp["complete"].as_bool().unwrap_or(true)
        && current.is_some_and(|current| stamp["fingerprint"].as_str() == Some(current.as_str()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stamp_matches_only_complete_verification_of_current_inputs() {
        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        fs::create_dir(root.join("src")).expect("create source directory");
        let source = root.join("src/model.rs");
        fs::write(&source, "before").expect("write model input");
        let hash = fingerprint(root).expect("fingerprint source");
        prepare_stamp(root, true, false)
            .expect("prepare stamp")
            .persist(root, None, None, &hash)
            .expect("stamp partial verification");
        assert!(!stamp_matches(root, false));
        prepare_stamp(root, true, true)
            .expect("prepare stamp")
            .persist(root, None, None, &hash)
            .expect("stamp completed verification");
        assert!(stamp_matches(root, false));
        prepare_stamp(root, true, false)
            .expect("prepare stamp")
            .persist(root, None, None, &hash)
            .expect("stamp partial verification");
        assert!(stamp_matches(root, false));

        let artifact = root.join("src/target/cache");
        create_dir_all_for(&artifact).expect("create ignored cache directory");
        fs::write(artifact, "ignored build output").expect("write build output");
        assert!(stamp_matches(root, false));
        fs::write(root.join("README.md"), "documentation").expect("write documentation");
        assert!(stamp_matches(root, false));

        fs::write(source, "after").expect("change source");
        assert!(!stamp_matches(root, false));
        assert!(
            prepare_stamp(root, true, true)
                .expect("prepare stamp")
                .persist(root, None, None, &hash)
                .is_err()
        );
    }

    fn write_file(root: &Path, relative: &str, contents: &[u8]) {
        let path = root.join(relative);
        create_dir_all_for(&path).expect("create parent directory");
        fs::write(path, contents).expect("write file");
    }

    fn custom_build_dir_outputs() -> LakeOutputs {
        LakeOutputs {
            lean_lib_dir: PathBuf::from("formal/out/lib/lean"),
            ir_dir: PathBuf::from("formal/out/ir"),
            source_roots: vec![PathBuf::from("formal/src")],
            files: vec![
                PathBuf::from("formal/out/bin/bluffproof-oracle"),
                PathBuf::from("formal/out/lib/libformal_Specs.a"),
            ],
        }
    }

    fn stamp_custom_build_dir(root: &Path, outputs: &LakeOutputs) {
        let hash = fingerprint_with(root, None, &[], Some(outputs)).expect("fingerprint inputs");
        prepare_stamp(root, false, true)
            .expect("prepare stamp")
            .persist(root, None, Some(outputs), &hash)
            .expect("stamp verification");
        assert!(stamp_matches(root, true));
    }

    #[test]
    fn a_stamp_leaves_out_only_the_files_lake_accounts_for() {
        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        write_file(root, "formal/src/Specs/Alpha.lean", b"def x := 1");
        write_file(
            root,
            "formal/src/Oracle.Main.lean",
            b"def main : IO Unit := pure ()",
        );
        let outputs = custom_build_dir_outputs();
        stamp_custom_build_dir(root, &outputs);
        for built in [
            "formal/out/lib/lean/Specs/Alpha.olean",
            "formal/out/lib/lean/Specs/Alpha.olean.hash",
            "formal/out/lib/lean/Specs/Alpha.ilean",
            "formal/out/lib/lean/Specs/Alpha.trace",
            "formal/out/lib/lean/Oracle.Main.olean",
            "formal/out/ir/Specs/Alpha.c",
            "formal/out/ir/Specs/Alpha.c.hash",
            "formal/out/ir/Specs/Alpha.c.o.export.trace",
            "formal/out/ir/Specs/Alpha.setup.json",
            "formal/out/bin/bluffproof-oracle",
            "formal/out/bin/bluffproof-oracle.trace",
            "formal/out/bin/bluffproof-oracle.rsp",
            "formal/out/lib/libformal_Specs.a",
            "formal/out/lib/libformal_Specs.a.hash",
        ] {
            write_file(root, built, b"\x7fELF built");
            assert!(stamp_matches(root, true), "a `lake build` writes {built}");
        }

        for data in [
            "formal/out/cases.json",
            "formal/out/lib/cases.json",
            "formal/out/bin/cases",
            "formal/out/lib/cases.olean",
            "formal/out/lib/lean/cases.olean",
            "formal/out/lib/lean/cases.json.trace",
            "formal/out/lib/lean/Specs/Beta.olean",
            "formal/out/lib/lean/Specs/Alpha.c",
            "formal/out/ir/Specs/Alpha.olean",
            "formal/out/bin/bluffproof-oracle.json",
            "formal/out/bin/table",
        ] {
            write_file(root, data, b"\x7fELF [1]");
            stamp_custom_build_dir(root, &outputs);
            write_file(root, data, b"\x7fELF [2]");
            assert!(!stamp_matches(root, true), "{data} is an input");
            write_file(root, data, b"\x7fELF [1]");
            assert!(stamp_matches(root, true));
        }

        fs::remove_file(root.join("formal/src/Specs/Alpha.lean")).expect("remove source");
        write_file(root, "formal/src/Specs/Alpha.lean", b"def x := 1");
        write_file(root, "formal/out/lib/lean/Specs/Alpha.olean", b"rebuilt");
        assert!(stamp_matches(root, true));

        let stamp_path = root.join(STAMP);
        let stamp: Value =
            serde_json::from_slice(&fs::read(&stamp_path).expect("read stamp")).expect("stamp");
        assert_eq!(
            stamp[LAKE_OUTPUTS],
            json!({
                "lean_lib_dir": "formal/out/lib/lean",
                "ir_dir": "formal/out/ir",
                "source_roots": ["formal/src"],
                "files": ["formal/out/bin/bluffproof-oracle", "formal/out/lib/libformal_Specs.a"],
            })
        );
        let field = |key: &str, value: Value| {
            let mut forged = stamp[LAKE_OUTPUTS].clone();
            forged[key] = value;
            forged
        };
        for hidden in [
            json!(["formal/out/bin", "formal/out/lib"]),
            json!("formal"),
            field("lean_lib_dir", json!("formal")),
            field("ir_dir", json!("src")),
            field("ir_dir", json!("formal/../src")),
            field("source_roots", json!(["src"])),
            field("source_roots", json!(["../formal"])),
            field("files", json!(["formal"])),
            field("files", json!(["formal/out/lib/lean/../cases.json"])),
            field("files", json!([""])),
            field("extra", json!([])),
        ] {
            let mut forged = stamp.clone();
            forged[LAKE_OUTPUTS] = hidden.clone();
            fs::write(&stamp_path, forged.to_string()).expect("forge stamp");
            assert!(!stamp_matches(root, true), "{hidden}");
        }
        fs::write(&stamp_path, stamp.to_string()).expect("restore stamp");
        assert!(stamp_matches(root, true));
    }

    #[test]
    fn a_stamp_without_lake_outputs_records_none() {
        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        fs::write(root.join("model.rs"), "model").expect("write input");
        let hash = fingerprint(root).expect("fingerprint inputs");
        prepare_stamp(root, true, true)
            .expect("prepare stamp")
            .persist(root, None, None, &hash)
            .expect("stamp verification");
        let stamp: Value = serde_json::from_slice(&fs::read(root.join(STAMP)).expect("read stamp"))
            .expect("stamp");
        assert!(stamp.get(LAKE_OUTPUTS).is_none(), "{stamp}");
    }
}
