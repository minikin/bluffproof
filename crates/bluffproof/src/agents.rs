mod guard;
mod lifecycle;
mod walk;

pub(crate) use lifecycle::{Agent, Event, run_hook};

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{ErrorKind, Read as _, Write as _};
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde_json::{Value, json};

use crate::config::Config;
use crate::diagnostics::{Code, CommandReport, Failure, Stage};
use crate::gherkin::compiler::{apply_installation, read_optional};
use crate::project_fs::{Entry, ProjectRoot, describe, open_regular};
use crate::verify::create_dir_all_for;

use walk::{Input, Inputs};

const BEGIN: &str = "<!-- BEGIN BLUFFPROOF -->";
const END: &str = "<!-- END BLUFFPROOF -->";
const RULES: &str = "\
- Before your first change here, read `bluffproof guide`. It explains every step.
- Get human approval before changing an existing feature in `specs/`. Never weaken a rule, scenario, theorem or adapter to get a pass.
- Run `bluffproof compile` after changing a feature. Edit the model and proofs outside the generated regions.
- Prove each rule as a property of the model. Remove every `sorry` and run `bluffproof verify --proof-only`.
- While proving one spec, run `bluffproof verify --proof-only --spec <Name>` for a faster check. It does not replace the full verify.
- Connect the parity harness to the production implementation. After your last edit, run `bluffproof verify --require-suites`.
";
/// Added to the rules of a project that compiles `OpenSpec` capabilities.
const OPENSPEC_RULES: &str = "\
- Treat the OpenSpec specs listed under `[openspec]` in `.bluffproof.toml` like features: get human approval before changing one, and write typed values in its scenarios (`- **GIVEN** weightGrams is 500`).
- List a change under `[openspec] changes` to verify its deltas before `openspec archive`. Remove it from the list after archiving.
";
const SKILL_HEADER: &str = "\
---
name: bluffproof
description: Write rules in plain language, prove a Lean model of them, and compare the real code with it. Use when adding or changing behavior that Bluffproof verifies.
---
";
const SKILL_BODY: &str = "\
Read `bluffproof guide` first. It has the feature syntax, proofs that work, adapters and a table of error messages. This is the short version.

### 1. The human owns the rules

- Draft a new `.feature.md` under `specs/`, show the rules in plain language with an example at each limit, and wait for approval before you prove anything.
- Get explicit approval before you change an existing feature or an OpenSpec requirement that Bluffproof compiles. `bluffproof diff --base <ref>` lists what a branch removed, changed or loosened.

### 2. Compile

Run `bluffproof compile` after every change to a feature. It never changes a model or proof you wrote. When your code no longer fits the feature, it exits 10 and names the lines to change.

Values in a step are `true`, `false`, whole numbers, one bare word, or text in double quotes: `reason is \"over the limit\"`. Tables under a step start with `| field | value |`. Compare the field types that `compile` prints with what you meant.

To rename a feature, keep its old name with `@slug(<old-slug>)`. Do not delete or move the generated files.

Never edit lines between `-- BEGIN GENERATED` and `-- END GENERATED`, `formal/Specs/OracleWire.lean` or the `*Check.lean` file of a feature.

### 3. Model and prove

Edit `formal/Specs/<SpecName>.lean` with your file editing tool, not with a script:

1. Write a total `def evaluate` from the approved rules, not from the code.
2. Use plain `def`, `theorem`, `structure` and `inductive`. `notation`, `variable`, `local`, `set_option` and most other commands are refused, an `instance` must be for a type you declare, and no name may hide one of Lean such as `min`.
3. Replace every `sorry` stub with a theorem that states the whole rule about `evaluate`.
4. Run `bluffproof verify --proof-only --spec <SpecName>` until it passes. It checks one spec and does not run your code.

### 4. Compare the real code and finish

1. Make the `evaluate` function of the generated test call the production function. Convert values there and nothing else.
2. Run `bluffproof verify --require-suites`, without `--spec` or `--proof-only`, after your final edit. Rely on `decision` in `--format json`, not on the exit code: only `passed` means that the code was compared.
3. When it prints a counterexample, check the input against the approved rules and fix the side that breaks them. Never relax a rule, theorem, adapter or test. If the rules do not settle it, ask the human.
4. Report what was proved for the model, how many inputs were compared, and what the human has to trust.
";
const WRAPPER: &str = include_str!("agents/hook.sh");
pub(crate) const WRAPPER_PATH: &str = ".agents/hooks/bluffproof-hook.sh";
const STAMP: &str = "formal/.lake/bluffproof-verified.json";
static NEXT_STAMP: AtomicUsize = AtomicUsize::new(0);
const STAMP_SCHEMA: u64 = 1;
/// The verification rules epoch a stamp records with the crate version. A stamp from another
/// version or epoch is stale. Bump it with every change to what verification accepts or to what
/// the fingerprint covers, so a stamp an older, looser verifier wrote stops allowing a stop.
const STAMP_RULES: u64 = 12;
const SESSION: &str = "formal/.lake/bluffproof-sessions.json";
const SESSION_LOCK: &str = "formal/.lake/bluffproof-sessions.lock";

#[derive(Clone, Copy, Default)]
pub(crate) struct AgentsOptions {
    pub(crate) check: bool,
    pub(crate) json: bool,
}

pub(crate) fn run_agents(root: &Path, options: AgentsOptions) -> i32 {
    let result = install(root, options.check);
    if options.json {
        let updated = result.as_ref().ok().copied().flatten().unwrap_or(0);
        let details = std::iter::once(("agentFiles".into(), json!(updated)));
        let report = CommandReport::new("agents", details.collect());
        return match result {
            Ok(_) => {
                report.print();
                0
            }
            Err(failure) => {
                let code = failure.code.exit_code();
                report.failed(root, &[failure]).print();
                code
            }
        };
    }
    match result {
        Ok(None) => 0,
        Ok(Some(0)) => {
            println!("Every agent file is up to date.");
            0
        }
        Ok(Some(count)) => {
            let files = if count == 1 { "file" } else { "files" };
            println!("Installed or updated {count} agent {files}.");
            0
        }
        Err(failure) => {
            eprintln!("error: {failure}");
            failure.code.exit_code()
        }
    }
}

/// Installs the agent files and returns how many it wrote, or only checks them.
fn install(root: &Path, check: bool) -> Result<Option<usize>, Failure> {
    let failed = |code| Failure::at(Stage::Agents, code);
    let installation = plan_install(root).map_err(failed(Code::Internal))?;
    if check {
        let checked = installation.check(root).map(|()| None);
        return checked.map_err(failed(Code::AgentFiles));
    }
    let count = installation.write_targets().count();
    let applied = apply_installation(root, installation).map(|()| Some(count));
    applied.map_err(failed(Code::Internal))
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
    let openspec = if matches!(crate::gherkin::openspec::configured(root), Ok(Some(_))) {
        OPENSPEC_RULES
    } else {
        ""
    };
    let mut files = Vec::new();
    for (name, header, title) in docs {
        files.push(planned_doc(root, name, header, title, openspec)?);
    }
    for (name, agent) in [
        (".claude/settings.json", Agent::Claude),
        (".codex/hooks.json", Agent::Codex),
        (".agents/hooks.json", Agent::Antigravity),
    ] {
        files.push(planned_hooks(root, name, agent)?);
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

/// The rules or skill file `name` as it should read, and whether that differs from what is there.
fn planned_doc(
    root: &Path,
    name: &str,
    header: &str,
    title: &str,
    openspec: &str,
) -> Result<(PathBuf, bool, String), String> {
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
    let managed = format!("{BEGIN}\n\n## {title}\n\n{pointer}{body}{openspec}\n{END}");
    let updated = merge_markdown(source.as_deref(), header, &managed)
        .map_err(|message| format!("{name}: {message}"))?;
    Ok((path, source.as_deref() != Some(&updated), updated))
}

/// The settings file `name` with the hooks of `agent` merged in, and whether they changed it.
fn planned_hooks(root: &Path, name: &str, agent: Agent) -> Result<(PathBuf, bool, String), String> {
    let path = root.join(name);
    let source = read_optional(&path)?;
    let mut settings: Value = match source {
        Some(source) => serde_json::from_str(&source).map_err(|err| format!("{name}: {err}"))?,
        None => json!({}),
    };
    let changed =
        merge_hooks(&mut settings, agent).map_err(|message| format!("{name}: {message}"))?;
    let updated = serde_json::to_string_pretty(&settings).map_err(|err| err.to_string())?;
    Ok((path, changed, format!("{updated}\n")))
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
    for event in ["PreToolUse", "PostToolUse", "SessionStart", "Stop"] {
        let matcher = hook_matcher(agent, event);
        let entries = hooks
            .entry(event)
            .or_insert_with(|| json!([]))
            .as_array_mut()
            .ok_or_else(|| format!("{key}.{event} must be an array"))?;
        let hook = json!({"type": "command", "command": hook_command(agent, event)});
        let flat = agent == Agent::Antigravity && matcher.is_none();
        changed |= merge_hook_entries(entries, matcher, &hook, flat)?;
    }
    Ok(changed)
}

/// The tools an event runs for, or `None` for an event that has none.
fn hook_matcher(agent: Agent, event: &str) -> Option<&'static str> {
    let is_before = event == "PreToolUse";
    if !is_before && event != "PostToolUse" {
        return None;
    }
    Some(match agent {
        Agent::Claude => "Edit|Write|MultiEdit|Bash",
        Agent::Codex => "^(Bash|apply_patch)$",
        Agent::Antigravity if is_before => "edit_file|write_file|run_command",
        Agent::Antigravity => "edit_file|write_file",
    })
}

fn hook_command(agent: Agent, event: &str) -> String {
    match agent {
        Agent::Claude => format!("\"$CLAUDE_PROJECT_DIR\"/{WRAPPER_PATH} claude {event}"),
        Agent::Codex => format!(
            "sh -c 'd=$PWD; while [ \"$d\" != / ] && [ ! -f \"$d/{WRAPPER_PATH}\" ]; do d=$(dirname \"$d\"); done; if [ -x \"$d/{WRAPPER_PATH}\" ]; then exec \"$d/{WRAPPER_PATH}\" codex {event}; else cat >/dev/null 2>&1 || true; printf \"{{}}\\n\"; fi'"
        ),
        Agent::Antigravity => format!("./hooks/bluffproof-hook.sh antigravity {event}"),
    }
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
    ignored_path_except(path, &|_| false)
}

/// `ignored_path`, except that a component is never ignored by name when `walked` holds for the
/// path up to and including it.
fn ignored_path_except(path: &Path, walked: &impl Fn(&Path) -> bool) -> bool {
    let mut prefix = PathBuf::new();
    path.starts_with("docs")
        || path.components().any(|part| {
            prefix.push(part);
            ignored_entry(part.as_os_str()) && !walked(&prefix)
        })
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
    input_files_from(root, config_path, &|_, relative| include(relative))
}

/// The files below each input path, walking an entry when `include` holds for the input path it
/// is under and the entry's path relative to it.
fn input_files_from(
    root: &Path,
    config_path: Option<&Path>,
    include: &impl Fn(&Path, &Path) -> bool,
) -> Result<BTreeMap<PathBuf, bool>, String> {
    let mut files = BTreeMap::new();
    for path in input_paths(root, config_path)? {
        paths(
            &path,
            &path,
            &mut BTreeSet::new(),
            &mut files,
            &|relative| include(&path, relative),
        )?;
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
    let guard = root.join(guard::GUARD_DIR);
    paths(
        &guard,
        &guard,
        &mut BTreeSet::new(),
        &mut protected_files,
        &|_| true,
    )?;
    Ok(ReportInputAliases {
        fingerprinted: InputIdentities::collect(input_files(
            root,
            config_path,
            &fingerprint_input,
        )?)?,
        protected: InputIdentities::collect(protected_files)?,
    })
}

/// The input fingerprint of `root`. When the stamp records the `LakeOutputs` of a custom
/// `buildDir`, it walks that directory and leaves out the same files the stamp does, so a session
/// baseline sees a file in a `buildDir` named `target`.
pub(crate) fn fingerprint(root: &Path) -> Result<String, String> {
    let outputs = read_stamp(root).and_then(|stamp| recorded_lake_outputs(&stamp).ok().flatten());
    hook_fingerprint(root, outputs.as_ref())
}

fn hook_fingerprint(root: &Path, outputs: Option<&LakeOutputs>) -> Result<String, String> {
    snapshot_within(root, None, &[], outputs, HOOK_BUDGET).map(|snapshot| snapshot.fingerprint)
}

/// What Lake writes to the output directories of a custom `buildDir`, as paths relative to the
/// project root. Each `lake build` rewrites these files, so the snapshots and the stamp leave them
/// out. A file is left out only when Lake accounts for it: a module artifact whose module has a
/// source, an executable or native library the configuration declares, or a record Lake keeps
/// beside one of those. Any other file in those directories stays an input, even when it is named
/// like an artifact.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct LakeOutputs {
    pub(crate) build_dir: PathBuf,
    pub(crate) lean_lib_dir: PathBuf,
    pub(crate) ir_dir: PathBuf,
    pub(crate) bin_dir: PathBuf,
    pub(crate) native_lib_dir: PathBuf,
    /// The directories Lake resolves module names in: the package `srcDir` and each target's.
    pub(crate) source_roots: Vec<PathBuf>,
    /// Executables and native libraries, by exact path.
    pub(crate) files: Vec<PathBuf>,
}

/// The module artifacts Lake v4.36 writes to `leanLibDir`, after `Lake/Config/Module.lean`, each
/// with the records Lake keeps beside it (`Module.cacheOutputHashes`).
const LEAN_LIB_ARTIFACTS: &[(&str, &[&str])] = &[
    (".olean", &[".hash"]),
    (".olean.server", &[".hash"]),
    (".olean.private", &[".hash"]),
    (".ilean", &[".hash"]),
    (".ir", &[".hash"]),
    (".ir.sig", &[".hash"]),
    (".trace", &[]),
    (".ir.trace", &[]),
];
/// The module artifacts in `irDir`. Object files are built by `buildArtifactUnlessUpToDate`,
/// which keeps a `.hash` and a `.trace` beside each.
const IR_ARTIFACTS: &[(&str, &[&str])] = &[
    (".c", &[".hash"]),
    (".bc", &[".hash"]),
    (".ltar", &[".hash"]),
    (".c.o.export", &[".hash", ".trace"]),
    (".c.o.noexport", &[".hash", ".trace"]),
    (".bc.o", &[".hash", ".trace"]),
    (".setup.json", &[]),
    (".irsetup.json", &[]),
];
/// The records beside an executable or library: `.hash` and `.trace` from
/// `buildArtifactUnlessUpToDate`, and the `.rsp` response file `mkArgs` in
/// `Lake/Build/Actions.lean` writes for each link.
const LINKED_RECORDS: &[&str] = &[".hash", ".trace", ".rsp"];

impl LakeOutputs {
    /// Whether Lake accounts for `relative`, a path below `root`.
    fn accounts(&self, root: &Path, relative: &Path) -> bool {
        let Some(name) = relative.to_str() else {
            return false;
        };
        let records = LINKED_RECORDS.iter().filter_map(|record| {
            name.strip_suffix(record)
                .map(|artifact| (artifact, Some(*record)))
        });
        std::iter::once((name, None))
            .chain(records)
            .any(|(artifact, record)| {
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
                                kinds.iter().any(|(kind, records)| {
                                    record.is_none_or(|record| records.contains(&record))
                                        && module
                                            .strip_suffix(kind)
                                            .is_some_and(|stem| self.has_source(root, stem))
                                })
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

    fn output_dirs(&self) -> [&PathBuf; 5] {
        [
            &self.build_dir,
            &self.lean_lib_dir,
            &self.ir_dir,
            &self.bin_dir,
            &self.native_lib_dir,
        ]
    }

    /// Whether `relative` is one of the output directories or leads to one. The walk never prunes
    /// those by name, so a `buildDir` named `target` or `node_modules` is still classified file by
    /// file.
    fn walks(&self, relative: &Path) -> bool {
        self.output_dirs()
            .into_iter()
            .any(|dir| dir.starts_with(relative))
    }
}

/// The verification inputs at one moment: the fingerprint and, to name what changed, a digest
/// of each input by its path.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct InputSnapshot {
    pub(crate) fingerprint: String,
    files: BTreeMap<PathBuf, u128>,
    /// Links to something outside the project that is too large to read.
    pub(crate) unread: Vec<PathBuf>,
}

impl InputSnapshot {
    /// The inputs added, removed or changed between `self` and `later`, in path order.
    pub(crate) fn changes(&self, later: &Self) -> Vec<PathBuf> {
        let paths = self.files.keys().chain(later.files.keys());
        paths
            .filter(|path| self.files.get(*path) != later.files.get(*path))
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }
}

/// 128-bit FNV-1a over length-prefixed chunks.
struct Fnv(u128);

impl Fnv {
    fn new() -> Self {
        Self(0x6c62_272e_07bb_0142_62b8_2175_6295_c58d)
    }

    fn feed(&mut self, bytes: &[u8]) {
        self.add(&(bytes.len() as u64).to_le_bytes());
        self.add(bytes);
    }

    fn add(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 ^= u128::from(*byte);
            self.0 = self
                .0
                .wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013b);
        }
    }
}

/// What a hook reads at most. It runs on every event, also in a repository nobody has reviewed,
/// so a project over this is reported as not verified instead of being read in full.
const HOOK_BUDGET: Budget = Budget {
    entries: 200_000,
    bytes: 2 * 1024 * 1024 * 1024,
};
/// `verify` runs the project's own code, so a limit would protect nothing there.
const NO_LIMIT: Budget = Budget {
    entries: usize::MAX,
    bytes: u64::MAX,
};

/// How many files and directories to look at, and how many bytes to read.
#[derive(Clone, Copy)]
struct Budget {
    entries: usize,
    bytes: u64,
}

/// The input fingerprint, leaving out each file in `excluded` and every file under an excluded
/// directory, and the files Lake accounts for in `lake_outputs`.
pub(crate) fn fingerprint_with(
    root: &Path,
    config_path: Option<&Path>,
    excluded: &[PathBuf],
    lake_outputs: Option<&LakeOutputs>,
) -> Result<String, String> {
    snapshot_with(root, config_path, excluded, lake_outputs).map(|snapshot| snapshot.fingerprint)
}

/// The inputs `fingerprint_with` reads, with the digest of each.
pub(crate) fn snapshot_with(
    root: &Path,
    config_path: Option<&Path>,
    excluded: &[PathBuf],
    lake_outputs: Option<&LakeOutputs>,
) -> Result<InputSnapshot, String> {
    snapshot_within(root, config_path, excluded, lake_outputs, NO_LIMIT)
}

fn snapshot_within(
    root: &Path,
    config_path: Option<&Path>,
    excluded: &[PathBuf],
    lake_outputs: Option<&LakeOutputs>,
    budget: Budget,
) -> Result<InputSnapshot, String> {
    let canonical =
        fs::canonicalize(root).map_err(|err| format!("resolving {}: {err}", root.display()))?;
    let root = canonical.as_path();
    let left_out = LeftOut::new(root, excluded, lake_outputs)?;
    let mut snapshot = Hashing {
        whole: Fnv::new(),
        bytes_left: budget.bytes,
    };
    let mut files = BTreeMap::new();
    let mut unread = Vec::new();
    let inputs = walk_inputs(root, config_path, lake_outputs, budget.entries)?;
    let links: Vec<&Path> = inputs
        .iter()
        .filter(|(_, input)| **input != Input::File)
        .map(|(path, _)| path.as_path())
        .collect();
    for (path, input) in &inputs {
        let may_alias = *input != Input::File
            || !path.starts_with(root)
            || links.iter().any(|link| path.starts_with(link));
        if left_out.contains(path, may_alias) {
            continue;
        }
        let label = path.strip_prefix(root).unwrap_or(path).to_path_buf();
        // A configuration that cannot be read is reported by whatever needs it.
        let optional = config_path.is_none() && label == Path::new(".bluffproof.toml");
        let digest = snapshot.input(path, &label, *input, optional)?;
        if *input == Input::Unread {
            unread.push(label.clone());
        }
        files.insert(label, digest);
    }
    Ok(InputSnapshot {
        fingerprint: format!("fnv128:{:032x}", snapshot.whole.0),
        files,
        unread,
    })
}

/// Every input of the project and of what its configuration names, by path.
fn walk_inputs(
    root: &Path,
    config_path: Option<&Path>,
    lake_outputs: Option<&LakeOutputs>,
    max_entries: usize,
) -> Result<Inputs, String> {
    let mut inputs = Inputs::new();
    for base in input_paths(root, config_path)? {
        let walked = |prefix: &Path| {
            base == root && lake_outputs.is_some_and(|outputs| outputs.walks(prefix))
        };
        let include = |relative: &Path| !ignored_path_except(relative, &walked);
        let left = max_entries.saturating_sub(inputs.len());
        inputs.extend(walk::walk(root, &base, &include, left)?);
    }
    Ok(inputs)
}

/// The files a snapshot leaves out: reports, and what Lake writes.
struct LeftOut<'a> {
    root: &'a Path,
    excluded: BTreeSet<PathBuf>,
    lake_outputs: Option<&'a LakeOutputs>,
}

impl<'a> LeftOut<'a> {
    fn new(
        root: &'a Path,
        excluded: &[PathBuf],
        lake_outputs: Option<&'a LakeOutputs>,
    ) -> Result<Self, String> {
        let resolve = |path: &PathBuf| {
            let absolute = std::path::absolute(path).map_err(|err| err.to_string())?;
            Ok(crate::verify::canonical_target(&absolute).unwrap_or(absolute))
        };
        Ok(Self {
            root,
            excluded: excluded
                .iter()
                .map(resolve)
                .collect::<Result<_, String>>()?,
            lake_outputs,
        })
    }

    fn contains(&self, file: &Path, resolve_link: bool) -> bool {
        if self.excluded.is_empty() && self.lake_outputs.is_none() {
            return false;
        }
        let matches =
            |path: &Path| self.excluded.iter().any(|dir| path.starts_with(dir)) || self.built(path);
        matches(file)
            || (resolve_link && fs::canonicalize(file).is_ok_and(|target| matches(&target)))
    }

    fn built(&self, path: &Path) -> bool {
        self.lake_outputs.is_some_and(|outputs| {
            path.strip_prefix(self.root)
                .is_ok_and(|relative| outputs.accounts(self.root, relative))
        })
    }
}

struct Hashing {
    /// Over all inputs.
    whole: Fnv,
    bytes_left: u64,
}

impl Hashing {
    /// Adds one input and returns its own digest.
    fn input(
        &mut self,
        path: &Path,
        label: &Path,
        input: Input,
        optional: bool,
    ) -> Result<u128, String> {
        let mut digest = Fnv::new();
        self.feed(&mut digest, label.as_os_str().as_encoded_bytes());
        self.feed(&mut digest, &[input as u8]);
        if input != Input::File {
            let target = fs::read_link(path)
                .map_err(|err| format!("reading link {}: {err}", path.display()))?;
            self.feed(&mut digest, target.as_os_str().as_encoded_bytes());
        }
        if input != Input::Unread
            && let Some(file) = regular_input_path(path, input == Input::Link)?
        {
            match open_regular(&file) {
                Ok(open) => self
                    .content(&mut digest, &open)
                    .map_err(|err| format!("reading {}: {err}", file.display()))?,
                Err(_) if optional => self.feed(&mut digest, &[]),
                Err(err) => return Err(format!("reading {}: {err}", file.display())),
            }
        }
        Ok(digest.0)
    }

    fn feed(&mut self, digest: &mut Fnv, bytes: &[u8]) {
        self.whole.feed(bytes);
        digest.feed(bytes);
    }

    /// Adds whether the file is executable, and its bytes.
    fn content(&mut self, digest: &mut Fnv, mut file: &fs::File) -> std::io::Result<()> {
        let metadata = file.metadata()?;
        self.feed(digest, &[(metadata.permissions().mode() & 0o111) as u8]);
        let mut buffer = vec![0; 64 * 1024];
        let mut length = 0_u64;
        loop {
            let count = file.read(&mut buffer)?;
            if count == 0 {
                break;
            }
            length += count as u64;
            self.bytes_left = self.bytes_left.checked_sub(count as u64).ok_or_else(|| {
                std::io::Error::other("there is more data to check than a session hook reads")
            })?;
            self.whole.add(&buffer[..count]);
            digest.add(&buffer[..count]);
        }
        // The length comes last, because a file can grow while it is read.
        self.whole.add(&length.to_le_bytes());
        digest.add(&length.to_le_bytes());
        Ok(())
    }
}

#[derive(serde::Deserialize, serde::Serialize)]
struct SessionBaselines {
    schema_version: u64,
    sessions: BTreeMap<String, String>,
}

fn read_sessions(root: &Path) -> Result<SessionBaselines, String> {
    let path = root.join(SESSION);
    let Some(source) = ProjectRoot::new(root)
        .read(&path)
        .map_err(|err| describe("reading", &path, &err))?
    else {
        return Ok(SessionBaselines {
            schema_version: STAMP_SCHEMA,
            sessions: BTreeMap::new(),
        });
    };
    let baselines: SessionBaselines = serde_json::from_slice(&source)
        .map_err(|err| format!("reading {}: {err}", path.display()))?;
    if baselines.schema_version != STAMP_SCHEMA {
        return Err(format!(
            "unsupported session baseline schema in {}",
            path.display()
        ));
    }
    Ok(baselines)
}

struct SessionLock(ProjectRoot);

impl SessionLock {
    fn acquire(root: &Path) -> Result<Self, String> {
        let project = ProjectRoot::new(root);
        let path = Path::new(SESSION_LOCK);
        let failed = |err| describe("locking", path, &err);
        project.create_parents(path).map_err(failed)?;
        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            match project.create_dir(path) {
                Ok(()) => return Ok(Self(project)),
                Err(err) if err.kind() == ErrorKind::AlreadyExists && Instant::now() < deadline => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(err) => return Err(failed(err)),
            }
        }
    }
}

impl Drop for SessionLock {
    fn drop(&mut self) {
        let _ = self.0.remove_dir(Path::new(SESSION_LOCK));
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
    write_record(root, Path::new(SESSION), &record)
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
    let project = ProjectRoot::new(root);
    let path = root.join(STAMP);
    match project.entry(&path) {
        Ok(Entry::Dir) => {
            return Err(format!(
                "verification stamp destination is a directory: {}",
                path.display()
            ));
        }
        Ok(_) => {}
        Err(err) => return Err(describe("writing", &path, &err)),
    }
    let timestamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|err| err.to_string())?
        .as_secs();
    Ok(PreparedStamp {
        staged: StagedRecord::new(project, &path)?,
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
            "verifier": verifier(),
        });
        if let Some(outputs) = lake_outputs {
            record[LAKE_OUTPUTS] = StampLakeOutputs::record(root, outputs)?;
        }
        self.staged.persist(format!("{record}\n").as_bytes())
    }
}

/// A record written to a new name beside its destination, so no reader sees half of it.
struct StagedRecord {
    file: fs::File,
    paths: RecordPaths,
}

struct RecordPaths {
    project: ProjectRoot,
    destination: PathBuf,
    temporary: PathBuf,
}

impl Drop for RecordPaths {
    fn drop(&mut self) {
        let _ = self.project.remove_file(&self.temporary);
    }
}

impl StagedRecord {
    fn new(project: ProjectRoot, destination: &Path) -> Result<Self, String> {
        let staging = |err| describe("staging", destination, &err);
        let temporary = destination.with_extension(format!(
            "tmp-{}-{}",
            std::process::id(),
            NEXT_STAMP.fetch_add(1, Ordering::Relaxed)
        ));
        project.create_parents(destination).map_err(staging)?;
        let file = project.create_new(&temporary).map_err(staging)?;
        let staged = Self {
            paths: RecordPaths {
                project,
                destination: destination.to_path_buf(),
                temporary,
            },
            file,
        };
        if let Ok(Entry::File { mode, .. }) = staged.paths.project.entry(destination) {
            staged
                .file
                .set_permissions(fs::Permissions::from_mode(mode))
                .map_err(|err| describe("preserving permissions of", destination, &err))?;
        }
        Ok(staged)
    }

    fn persist(self, contents: &[u8]) -> Result<(), String> {
        let Self { paths, mut file } = self;
        let result = file.write_all(contents);
        drop(file);
        result
            .and_then(|()| paths.project.rename(&paths.temporary, &paths.destination))
            .map_err(|err| describe("writing", &paths.destination, &err))
    }
}

/// Writes a file at a path the user gave, such as a report.
pub(crate) fn write_atomic(path: &Path, contents: &[u8]) -> Result<(), String> {
    create_dir_all_for(path)?;
    let dir = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = path
        .file_name()
        .ok_or_else(|| describe("writing", path, &"it names no file"))?;
    StagedRecord::new(ProjectRoot::new(dir), &dir.join(name))?.persist(contents)
}

/// Writes one of Bluffproof's own files in the project, never through a link.
pub(crate) fn write_in_project(root: &Path, path: &Path, contents: &[u8]) -> Result<(), String> {
    StagedRecord::new(ProjectRoot::new(root), &root.join(path))?.persist(contents)
}

fn write_record(root: &Path, path: &Path, record: &Value) -> Result<(), String> {
    write_in_project(root, path, format!("{record}\n").as_bytes())
}

/// The stamp field recording the `LakeOutputs` of a custom `buildDir`. Lake rewrites the files
/// they account for on every build, so the fingerprint leaves those files out.
const LAKE_OUTPUTS: &str = "lake_outputs";

#[derive(serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct StampLakeOutputs {
    build_dir: String,
    lean_lib_dir: String,
    ir_dir: String,
    bin_dir: String,
    native_lib_dir: String,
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
            build_dir: text(&outputs.build_dir)?,
            lean_lib_dir: text(&outputs.lean_lib_dir)?,
            ir_dir: text(&outputs.ir_dir)?,
            bin_dir: text(&outputs.bin_dir)?,
            native_lib_dir: text(&outputs.native_lib_dir)?,
            source_roots: texts(&outputs.source_roots)?,
            files: texts(&outputs.files)?,
        };
        serde_json::to_value(record).map_err(|err| err.to_string())
    }

    /// The recorded outputs, or `None` when the record could hide a file Lake does not write:
    /// every path must be a plain relative path in `formal/`, where Lake reads and writes. The
    /// output directories must sit strictly below `formal/` in a `buildDir` outside
    /// `formal/.lake`, and hold no source root. Each file must be in the bin, native library or
    /// Lean library directory and must not be a Lean source or a Lake configuration file. These
    /// are the layouts `lake_outputs` in `verify.rs` accepts.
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
        let outputs = LakeOutputs {
            build_dir: path(&self.build_dir, false)?,
            lean_lib_dir: path(&self.lean_lib_dir, true)?,
            ir_dir: path(&self.ir_dir, true)?,
            bin_dir: path(&self.bin_dir, true)?,
            native_lib_dir: path(&self.native_lib_dir, true)?,
            source_roots: paths(&self.source_roots, false)?,
            files: paths(&self.files, true)?,
        };
        let dirs = [
            &outputs.lean_lib_dir,
            &outputs.ir_dir,
            &outputs.bin_dir,
            &outputs.native_lib_dir,
        ];
        let linked_dirs = [
            &outputs.bin_dir,
            &outputs.native_lib_dir,
            &outputs.lean_lib_dir,
        ];
        let build_dir_ok = !outputs.build_dir.starts_with("formal/.lake")
            && dirs.iter().all(|dir| dir.starts_with(&outputs.build_dir))
            && !outputs
                .source_roots
                .iter()
                .any(|source| dirs.iter().any(|dir| source.starts_with(dir)));
        let files_ok = outputs.files.iter().all(|file| {
            let name = file.file_name().and_then(std::ffi::OsStr::to_str);
            linked_dirs
                .iter()
                .any(|dir| file.starts_with(dir) && file != *dir)
                && name.is_some_and(|name| {
                    !(Path::new(name).extension().is_some_and(|ext| ext == "lean")
                        || name.starts_with("lakefile.")
                        || name == "lean-toolchain"
                        || name == "lake-manifest.json")
                })
        });
        (build_dir_ok && files_ok).then_some(outputs)
    }
}

/// The current fingerprint without the files Lake accounts for under the `LakeOutputs` a stamp
/// records, or `None` when that record is malformed.
fn stamp_fingerprint(root: &Path, stamp: &Value) -> Option<String> {
    let outputs = recorded_lake_outputs(stamp).ok()?;
    hook_fingerprint(root, outputs.as_ref()).ok()
}

/// The `LakeOutputs` a stamp records, `Ok(None)` when it records none, or `Err` when the record
/// is malformed.
fn recorded_lake_outputs(stamp: &Value) -> Result<Option<LakeOutputs>, ()> {
    stamp.get(LAKE_OUTPUTS).map_or(Ok(None), |entry| {
        serde_json::from_value::<StampLakeOutputs>(entry.clone())
            .ok()
            .and_then(StampLakeOutputs::outputs)
            .map(Some)
            .ok_or(())
    })
}

/// The `LakeOutputs` a stamp would give back after recording `outputs`.
#[cfg(test)]
pub(crate) fn stamp_round_trip(root: &Path, outputs: &LakeOutputs) -> Option<LakeOutputs> {
    let record = StampLakeOutputs::record(root, outputs).ok()?;
    serde_json::from_value::<StampLakeOutputs>(record)
        .ok()?
        .outputs()
}

/// The identity of this verifier, which a stamp must match to count.
fn verifier() -> Value {
    json!({"version": env!("CARGO_PKG_VERSION"), "rules": STAMP_RULES})
}

fn read_stamp(root: &Path) -> Option<Value> {
    let bytes = ProjectRoot::new(root).read(Path::new(STAMP)).ok()??;
    serde_json::from_slice(&bytes).ok()
}

fn stamp_matches(root: &Path, require_suites: bool) -> bool {
    let Some(stamp) = read_stamp(root) else {
        return false;
    };
    let current = stamp_fingerprint(root, &stamp);
    stamp["schema_version"].as_u64() == Some(STAMP_SCHEMA)
        && stamp.get("verifier") == Some(&verifier())
        && (!require_suites || stamp["mode"] == "require_suites")
        && stamp["complete"].as_bool().unwrap_or(true)
        && current.is_some_and(|current| stamp["fingerprint"].as_str() == Some(current.as_str()))
        && !crate::verify::comes_with_a_commit(root, Path::new(STAMP))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_hook_says_what_is_too_much_to_read() {
        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        fs::write(root.join("one.rs"), "12345").expect("write input");
        fs::write(root.join("two.rs"), "12345").expect("write input");
        let within = |entries, bytes| {
            snapshot_within(root, None, &[], None, Budget { entries, bytes })
                .map(|snapshot| snapshot.fingerprint)
        };
        assert_eq!(within(2, 10), fingerprint(root));
        let err = within(1, 10).expect_err("too many files");
        assert!(err.contains("more than 1 files and directories"), "{err}");
        let err = within(2, 9).expect_err("too much data");
        assert!(err.contains("more data to check than"), "{err}");
    }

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
            files: vec![
                PathBuf::from("formal/out/bin/bluffproof-oracle"),
                PathBuf::from("formal/out/lib/libformal_Specs.a"),
            ],
            ..outputs_in("formal/out")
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
                "build_dir": "formal/out",
                "lean_lib_dir": "formal/out/lib/lean",
                "ir_dir": "formal/out/ir",
                "bin_dir": "formal/out/bin",
                "native_lib_dir": "formal/out/lib",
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

    fn stamp_record(root: &Path) -> Value {
        serde_json::from_slice(&fs::read(root.join(STAMP)).expect("read stamp")).expect("stamp")
    }

    #[test]
    fn a_stamp_from_another_verifier_is_stale() {
        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        fs::write(root.join("model.rs"), "model").expect("write input");
        let hash = fingerprint(root).expect("fingerprint inputs");
        prepare_stamp(root, false, true)
            .expect("prepare stamp")
            .persist(root, None, None, &hash)
            .expect("stamp verification");
        let stamp = stamp_record(root);
        assert_eq!(
            stamp["verifier"],
            json!({"version": env!("CARGO_PKG_VERSION"), "rules": STAMP_RULES}),
            "{stamp}"
        );
        assert!(stamp_matches(root, true));
        let mut older = stamp.clone();
        older
            .as_object_mut()
            .expect("stamp object")
            .remove("verifier");
        let mut earlier_rules = stamp.clone();
        earlier_rules["verifier"]["rules"] = json!(STAMP_RULES - 1);
        let mut other_version = stamp.clone();
        other_version["verifier"]["version"] = json!("0.0.0");
        let mut extra = stamp.clone();
        extra["verifier"]["build"] = json!("dev");
        for forged in [older, earlier_rules, other_version, extra] {
            fs::write(root.join(STAMP), forged.to_string()).expect("write stamp");
            assert!(!stamp_matches(root, true), "{forged}");
        }
        fs::write(root.join(STAMP), stamp.to_string()).expect("restore stamp");
        assert!(stamp_matches(root, true));
    }

    /// `LakeOutputs` for a package whose `buildDir` is `build`, with Lake's default layout inside.
    fn outputs_in(build: &str) -> LakeOutputs {
        let build = PathBuf::from(build);
        LakeOutputs {
            lean_lib_dir: build.join("lib/lean"),
            ir_dir: build.join("ir"),
            bin_dir: build.join("bin"),
            native_lib_dir: build.join("lib"),
            source_roots: vec![PathBuf::from("formal/src")],
            files: vec![build.join("bin/bluffproof-oracle")],
            build_dir: build,
        }
    }

    #[test]
    fn a_build_dir_is_walked_whatever_its_name() {
        for build in [
            "formal/target",
            "formal/node_modules",
            "formal/.git",
            "formal/.venv",
            "formal/x/.lake",
            "formal/target/out",
        ] {
            let project = tempfile::tempdir().expect("create project");
            let root = project.path();
            write_file(root, "formal/src/Specs/Alpha.lean", b"def x := 1");
            let data = format!("{build}/lib/cases.json");
            write_file(root, &data, b"[1]");
            let outputs = outputs_in(build);
            stamp_custom_build_dir(root, &outputs);
            let baseline = fingerprint(root).expect("session fingerprint");
            for built in [
                format!("{build}/lib/lean/Specs/Alpha.olean"),
                format!("{build}/bin/bluffproof-oracle"),
            ] {
                write_file(root, &built, b"built");
                assert!(stamp_matches(root, true), "a `lake build` writes {built}");
            }
            assert_eq!(fingerprint(root).as_ref(), Ok(&baseline), "{build}");
            write_file(root, &data, b"[2]");
            assert!(!stamp_matches(root, true), "{data} is an input");
            assert_ne!(
                fingerprint(root).as_ref(),
                Ok(&baseline),
                "the session baseline notices {data}"
            );
        }

        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        write_file(root, "formal/src/Specs/Alpha.lean", b"def x := 1");
        write_file(root, "formal/out/target/cases.json", b"[1]");
        write_file(root, "formal/target/cases.json", b"[1]");
        stamp_custom_build_dir(root, &outputs_in("formal/out"));
        write_file(root, "formal/out/target/cases.json", b"[2]");
        write_file(root, "formal/target/cases.json", b"[2]");
        assert!(
            stamp_matches(root, true),
            "only the configured directories are walked"
        );
    }

    #[test]
    fn build_records_follow_the_artifact_kind() {
        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        write_file(root, "formal/src/Specs/Alpha.lean", b"def x := 1");
        let outputs = custom_build_dir_outputs();
        stamp_custom_build_dir(root, &outputs);
        // A real Lake v4.36 build writes each of these.
        for built in [
            "formal/out/lib/lean/Specs/Alpha.olean.hash",
            "formal/out/lib/lean/Specs/Alpha.ilean.hash",
            "formal/out/lib/lean/Specs/Alpha.trace",
            "formal/out/ir/Specs/Alpha.c.hash",
            "formal/out/ir/Specs/Alpha.c.o.export.hash",
            "formal/out/ir/Specs/Alpha.c.o.export.trace",
            "formal/out/bin/bluffproof-oracle.hash",
            "formal/out/bin/bluffproof-oracle.rsp",
            "formal/out/bin/bluffproof-oracle.trace",
            "formal/out/lib/libformal_Specs.a.rsp",
            "formal/out/lib/libformal_Specs.a.trace",
        ] {
            write_file(root, built, b"record");
            assert!(stamp_matches(root, true), "a `lake build` writes {built}");
        }
        for data in [
            "formal/out/lib/lean/Specs/Alpha.olean.rsp",
            "formal/out/lib/lean/Specs/Alpha.olean.trace",
            "formal/out/lib/lean/Specs/Alpha.trace.hash",
            "formal/out/ir/Specs/Alpha.c.rsp",
            "formal/out/ir/Specs/Alpha.c.trace",
            "formal/out/ir/Specs/Alpha.setup.json.hash",
            "formal/out/ir/Specs/Alpha.c.o.export.rsp",
        ] {
            write_file(root, data, b"[1]");
            stamp_custom_build_dir(root, &outputs);
            write_file(root, data, b"[2]");
            assert!(!stamp_matches(root, true), "Lake never writes {data}");
        }
    }

    #[test]
    fn a_stamp_never_leaves_out_sources_or_files_outside_the_output_dirs() {
        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        write_file(root, "formal/src/Specs/Alpha.lean", b"def x := 1");
        write_file(root, "formal/Main.lean", b"def main : IO Unit := pure ()");
        write_file(root, "formal/lakefile.toml", b"name = \"f\"");
        write_file(root, "formal/lean-toolchain", b"leanprover/lean4:v4.36.0");
        write_file(root, "formal/lake-manifest.json", b"{}");
        write_file(root, "formal/out/bin/Main.lean", b"");
        write_file(root, "formal/out/cases.json", b"[1]");
        let outputs = custom_build_dir_outputs();
        stamp_custom_build_dir(root, &outputs);
        let stamp = stamp_record(root);
        let field = |key: &str, value: Value| {
            let mut forged = stamp[LAKE_OUTPUTS].clone();
            forged[key] = value;
            forged
        };
        for hidden in [
            field("files", json!(["formal/Main.lean"])),
            field("files", json!(["formal/lakefile.toml"])),
            field("files", json!(["formal/lean-toolchain"])),
            field("files", json!(["formal/lake-manifest.json"])),
            field("files", json!(["formal/out/bin/Main.lean"])),
            field("files", json!(["formal/out/cases.json"])),
            field("bin_dir", json!("formal")),
            field("bin_dir", json!("formal/src")),
            field("native_lib_dir", json!("formal/elsewhere")),
            field("lean_lib_dir", json!("formal/src")),
            field("build_dir", json!("formal/.lake/out")),
            field("source_roots", json!(["formal/out/lib"])),
        ] {
            let mut forged = stamp.clone();
            forged[LAKE_OUTPUTS] = hidden.clone();
            fs::write(root.join(STAMP), forged.to_string()).expect("forge stamp");
            assert!(!stamp_matches(root, true), "{hidden}");
        }
    }

    #[test]
    fn a_snapshot_names_the_inputs_that_changed() {
        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        write_file(root, "formal/src/Specs/Alpha.lean", b"def x := 1");
        write_file(root, "formal/out/bin/bluffproof-oracle.pdb", b"[1]");
        write_file(root, "formal/out/lib/gone.json", b"[1]");
        let outputs = custom_build_dir_outputs();
        let before = snapshot_with(root, None, &[], Some(&outputs)).expect("snapshot");
        assert_eq!(
            before.fingerprint,
            fingerprint_with(root, None, &[], Some(&outputs)).expect("fingerprint")
        );
        write_file(root, "formal/out/bin/bluffproof-oracle", b"built");
        write_file(root, "formal/out/bin/bluffproof-oracle.pdb", b"[2]");
        write_file(root, "formal/out/bin/added.json", b"[1]");
        fs::remove_file(root.join("formal/out/lib/gone.json")).expect("remove input");
        let after = snapshot_with(root, None, &[], Some(&outputs)).expect("snapshot");
        assert_eq!(
            before.changes(&after),
            [
                PathBuf::from("formal/out/bin/added.json"),
                PathBuf::from("formal/out/bin/bluffproof-oracle.pdb"),
                PathBuf::from("formal/out/lib/gone.json"),
            ]
        );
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

    #[cfg(unix)]
    #[test]
    fn excluded_paths_leave_out_direct_files_and_symlinks() {
        use std::os::unix::fs::symlink;

        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        write_file(root, "src/model.rs", b"v1");
        write_file(root, "reports/verify.json", b"old");
        write_file(root, "target/out/report.json", b"old");
        symlink(
            root.join("reports/verify.json"),
            root.join("linked_report.json"),
        )
        .expect("file symlink");
        symlink(root.join("target/out"), root.join("linked_out")).expect("dir symlink");

        let excluded = vec![
            root.join("reports/verify.json"),
            root.join("target/out/report.json"),
        ];
        let before = snapshot_with(root, None, &excluded, None).expect("snapshot");
        write_file(root, "reports/verify.json", b"new");
        write_file(root, "target/out/report.json", b"new");
        let after = snapshot_with(root, None, &excluded, None).expect("snapshot");
        assert_eq!(before.changes(&after), Vec::<PathBuf>::new());
    }
}
