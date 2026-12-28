use std::collections::BTreeSet;
use std::fs;
use std::io::{ErrorKind, Read as _, Write as _};
use std::path::{Path, PathBuf};

use super::PlannedCompile;
use crate::agents;
use crate::project_fs::{Entry, ProjectRoot, describe, is_same_file, read_regular, writing};

pub(crate) fn exists_or_symlink(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok()
}

pub(crate) fn read_optional(path: &Path) -> Result<Option<String>, String> {
    match read_regular(path) {
        Ok(content) => String::from_utf8(content)
            .map(Some)
            .map_err(|_| describe("reading", path, &"it is not UTF-8")),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
        Err(err) => Err(describe("reading", path, &err)),
    }
}

pub(super) fn apply_planned_compile(root: &Path, planned: &PlannedCompile) -> Result<(), String> {
    let project = ProjectRoot::new(root);
    ensure_writable_planned(&project, planned)?;
    preflight_file_size_limit(planned_write_size(planned, std::iter::empty()))?;
    let mut tx = WriteTransaction::new(project);
    let res = apply_planned_compile_with_tx(&mut tx, planned);
    commit_or_rollback(tx, res)
}

pub(super) fn apply_init_write_plan(
    root: &Path,
    path: &Path,
    pending_write: Option<String>,
    project_files: Vec<(PathBuf, String)>,
    planned: &PlannedCompile,
) -> Result<(), String> {
    let project = ProjectRoot::new(root);
    if pending_write.is_some() && !exists_or_symlink(path) {
        ensure_writable_target(&project, path)?;
    }
    for (file, _) in &project_files {
        if !exists_or_symlink(file) {
            ensure_writable_target(&project, file)?;
        }
    }
    ensure_writable_planned(&project, planned)?;
    let extra = pending_write
        .as_deref()
        .map(|source| (path, source))
        .into_iter()
        .chain(
            project_files
                .iter()
                .map(|(file, content)| (file.as_path(), content.as_str())),
        );
    preflight_file_size_limit(planned_write_size(planned, extra))?;
    let mut tx = WriteTransaction::new(project);
    let result = (|| -> Result<(), String> {
        if let Some(source) = pending_write {
            tx.write_new(path, &source)?;
        }
        for (file, content) in project_files {
            tx.write_new(&file, &content)?;
        }
        apply_planned_compile_with_tx(&mut tx, planned)
    })();
    commit_or_rollback(tx, result)
}

/// Writes the agent files alone, for `bluffproof agents`.
pub(crate) fn apply_installation(
    root: &Path,
    installation: agents::Installation,
) -> Result<(), String> {
    let planned = PlannedCompile {
        files: Vec::new(),
        removals: Vec::new(),
        installation: Some(installation),
        metadata_from: std::collections::BTreeMap::new(),
    };
    apply_planned_compile(root, &planned)
}

/// Replaces files that exist, all or none, with the checks `compile` makes before it writes.
pub(crate) fn replace_files(root: &Path, files: Vec<(PathBuf, String)>) -> Result<(), String> {
    let planned = PlannedCompile {
        files,
        removals: Vec::new(),
        installation: None,
        metadata_from: std::collections::BTreeMap::new(),
    };
    apply_planned_compile(root, &planned)
}

/// Largest file a transaction writes: new contents, plus the staged copy or recovery backup of
/// each file it replaces, plus the retired harness a renumbered harness is staged from.
pub(super) fn planned_write_size<'a>(
    planned: &'a PlannedCompile,
    extra: impl Iterator<Item = (&'a Path, &'a str)>,
) -> u64 {
    let migrated_sources = planned
        .metadata_from
        .iter()
        .filter(|(dest, _)| !exists_or_symlink(dest))
        .map(|(_, source)| fs::metadata(source).map_or(0, |meta| meta.len()));
    let installation = planned
        .installation
        .iter()
        .flat_map(agents::Installation::write_targets);
    let writes = planned
        .files
        .iter()
        .map(|(path, content)| (path.as_path(), content.as_str()));
    writes
        .chain(installation)
        .chain(extra)
        .filter(|(path, content)| fs::read(path).ok().as_deref() != Some(content.as_bytes()))
        .map(|(path, content)| {
            let existing = fs::metadata(path).map_or(0, |meta| meta.len());
            existing.max(content.len() as u64)
        })
        .chain(migrated_sources)
        .max()
        .unwrap_or(0)
}

/// Creates a directory under the system temp dir that did not exist before, so cleanup can never
/// remove a file this run did not create.
#[cfg(unix)]
pub(super) fn create_owned_temp_dir(label: &str) -> Result<PathBuf, String> {
    let base = std::env::temp_dir();
    for idx in 0..1000 {
        let dir = base.join(format!("bluffproof-{label}-{}-{idx}", std::process::id()));
        match fs::create_dir(&dir) {
            Ok(()) => return Ok(dir),
            Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
            Err(err) => return Err(format!("creating {}: {err}", dir.display())),
        }
    }
    Err(format!(
        "cannot create a private directory in {}",
        base.display()
    ))
}

#[cfg(unix)]
fn probe_file_size_limit(max_bytes: u64) -> Result<(), String> {
    use std::process::Command;
    let dir = create_owned_temp_dir("fsize")?;
    let probe = dir.join("probe");
    let status = Command::new("/bin/sh")
        .args([
            "-c",
            "trap '' XFSZ; dd if=/dev/zero bs=1 count=1 seek=\"$1\" of=\"$2\" 2>/dev/null",
            "sh",
        ])
        .arg((max_bytes - 1).to_string())
        .arg(&probe)
        .status();
    let _ = fs::remove_file(&probe);
    let _ = fs::remove_dir(&dir);
    match status {
        Ok(status) if !status.success() => Err(format!(
            "the file size limit (ulimit -f) is below the {max_bytes} bytes this command writes; raise it and retry"
        )),
        _ => Ok(()),
    }
}

// A write past RLIMIT_FSIZE raises SIGXFSZ, which kills the process before rollback can run.
// Probing in a child that ignores the signal turns the limit into an ordinary error up front.
#[cfg(unix)]
fn preflight_file_size_limit(max_bytes: u64) -> Result<(), String> {
    use std::process::Command;
    if max_bytes == 0 {
        return Ok(());
    }
    let Ok(limit) = Command::new("/bin/sh").args(["-c", "ulimit -f"]).output() else {
        return Ok(());
    };
    if !limit.status.success() || String::from_utf8_lossy(&limit.stdout).trim() == "unlimited" {
        return Ok(());
    }
    probe_file_size_limit(max_bytes)
}

#[cfg(not(unix))]
fn preflight_file_size_limit(_max_bytes: u64) -> Result<(), String> {
    Ok(())
}

fn write_planned_file(
    tx: &mut WriteTransaction,
    planned: &PlannedCompile,
    path: &Path,
    content: &str,
) -> Result<(), String> {
    match planned.metadata_from.get(path) {
        Some(template) if !exists_or_symlink(path) => {
            tx.create_dirs_for(path)?;
            tx.write_new_staged_from(path, content, Some(template))
        }
        _ => tx.write_if_changed(path, content),
    }
}

fn apply_planned_compile_with_tx(
    tx: &mut WriteTransaction,
    planned: &PlannedCompile,
) -> Result<(), String> {
    for (path, content) in &planned.files {
        write_planned_file(tx, planned, path, content)?;
    }
    for path in &planned.removals {
        tx.remove_file(path)?;
    }
    if let Some(installation) = &planned.installation {
        tx.apply_installation(installation)?;
    }
    Ok(())
}

fn commit_or_rollback(mut tx: WriteTransaction, result: Result<(), String>) -> Result<(), String> {
    match result {
        Ok(()) => tx.commit(),
        Err(err) => {
            let rollback_errs = tx.rollback();
            if rollback_errs.is_empty() {
                Err(err)
            } else {
                Err(format!(
                    "{err}\nrollback incomplete:\n{}",
                    rollback_errs.join("\n")
                ))
            }
        }
    }
}

fn ensure_writable_installation(
    project: &ProjectRoot,
    installation: &agents::Installation,
) -> Result<(), String> {
    for (path, content) in installation.write_targets() {
        ensure_writable_unless_current(project, path, content)?;
    }
    if let Some(wrapper) = installation.wrapper_chmod_target()
        && !exists_or_symlink(wrapper)
    {
        ensure_writable_parent(project, wrapper)?;
    }
    Ok(())
}

fn ensure_writable_planned(project: &ProjectRoot, planned: &PlannedCompile) -> Result<(), String> {
    for (path, content) in &planned.files {
        ensure_writable_unless_current(project, path, content)?;
    }
    for path in &planned.removals {
        if exists_or_symlink(path) {
            ensure_writable_removable(project, path)?;
        }
    }
    if let Some(installation) = &planned.installation {
        ensure_writable_installation(project, installation)?;
    }
    Ok(())
}

/// A file that already holds `content` is not written, so it may be read-only.
fn ensure_writable_unless_current(
    project: &ProjectRoot,
    path: &Path,
    content: &str,
) -> Result<(), String> {
    if read_optional(path)?.as_deref() == Some(content) {
        return Ok(());
    }
    ensure_writable_target(project, path)
}

fn ensure_writable_removable(project: &ProjectRoot, path: &Path) -> Result<(), String> {
    ensure_writable_parent(project, path)?;
    match project.entry(path) {
        Ok(Entry::File { .. } | Entry::Missing) => Ok(()),
        Ok(_) => Err(format!("{} is not a regular file", path.display())),
        Err(err) => Err(format!("checking {}: {err}", path.display())),
    }
}

fn ensure_writable_target(project: &ProjectRoot, path: &Path) -> Result<(), String> {
    match project.entry(path) {
        Ok(Entry::File { .. }) => project.open_to_write(path).map(drop).map_err(writing(path)),
        Ok(Entry::Missing) => ensure_writable_parent(project, path),
        Ok(_) => Err(format!("{} is not a regular file", path.display())),
        Err(err) => Err(format!("checking {}: {err}", path.display())),
    }
}

pub(super) struct FileBackup {
    pub(super) path: PathBuf,
    pub(super) bytes: Vec<u8>,
    pub(super) recovery: PathBuf,
    pub(super) permissions: fs::Permissions,
}

pub(super) enum RollbackOp {
    Created(PathBuf),
    InPlaceBackup(FileBackup),
    StagedReplace {
        target: PathBuf,
        staged: PathBuf,
    },
    StagedRemoval {
        original: PathBuf,
        staged: PathBuf,
    },
    Chmod {
        path: PathBuf,
        permissions: fs::Permissions,
    },
}

pub(super) struct WriteTransaction {
    /// Every path in the project is reached through this, so no write follows a link.
    project: ProjectRoot,
    pub(super) seen: BTreeSet<PathBuf>,
    created_dirs: Vec<PathBuf>,
    pub(super) ops: Vec<RollbackOp>,
    stage_counter: usize,
    committed: bool,
}

fn write_temp_file_raw(temp: &Path, bytes: &[u8]) -> Result<(), std::io::Error> {
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(temp)?;
    if let Err(err) = file.write_all(bytes).and_then(|()| file.flush()) {
        let _ = fs::remove_file(temp);
        return Err(err);
    }
    Ok(())
}

/// Refuses to replace a file that carries an access control list: the staged copy keeps mode
/// and extended attributes, but not every platform carries the ACL over, and a silent loss of
/// access rules is worse than an error.
fn refuse_acl(path: &Path, file: &fs::File) -> Result<(), String> {
    acl_verdict(path, has_acl(path, file))
}

pub(super) fn acl_verdict(path: &Path, found: Result<bool, String>) -> Result<(), String> {
    match found {
        Ok(false) => Ok(()),
        Ok(true) => Err(format!(
            "{} has an access control list, which regenerating it could drop. Remove the ACL, run the command again, then restore it.",
            path.display()
        )),
        Err(err) => Err(format!(
            "cannot tell whether {} has an access control list ({err}), so it is left unchanged. Make it readable, then run the command again.",
            path.display()
        )),
    }
}

#[cfg(all(unix, not(target_os = "linux")))]
fn ls_output(program: &str, flags: &str, path: &Path) -> Result<Vec<u8>, String> {
    let out = std::process::Command::new(program)
        .arg(flags)
        .arg(path)
        .output()
        .map_err(|err| format!("running {program}: {err}"))?;
    if !out.status.success() {
        return Err(format!(
            "{program} {flags} failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(out.stdout)
}

#[cfg(target_os = "macos")]
fn has_acl(path: &Path, _file: &fs::File) -> Result<bool, String> {
    // `ls -lde` prints one line for the file and one more per ACL entry.
    let out = ls_output("/bin/ls", "-lde", path)?;
    Ok(out.split(|&b| b == b'\n').filter(|l| !l.is_empty()).count() > 1)
}

// uutils `ls`, the default on Ubuntu 26.04, marks any extended attribute with `+`, so Linux
// reads the attribute names the kernel stores ACLs under instead.
#[cfg(target_os = "linux")]
fn has_acl(_path: &Path, file: &fs::File) -> Result<bool, String> {
    const ACL_NAMES: [&[u8]; 4] = [
        b"system.posix_acl_access",
        b"system.posix_acl_default",
        b"system.nfs4_acl",
        b"system.richacl",
    ];
    match xattr_names(file) {
        Ok(names) => Ok(names
            .split(|&byte| byte == 0)
            .any(|name| ACL_NAMES.contains(&name))),
        Err(rustix::io::Errno::NOTSUP) => Ok(false),
        Err(err) => Err(err.to_string()),
    }
}

#[cfg(all(unix, not(any(target_os = "macos", target_os = "linux"))))]
fn has_acl(path: &Path, _file: &fs::File) -> Result<bool, String> {
    // `ls -ld` marks a file with an ACL by a `+` after the mode bits.
    let out = ls_output("ls", "-ld", path)?;
    let mark = out.get(10).ok_or("ls -ld printed no mode string")?;
    Ok(*mark == b'+')
}

/// Creates a fresh `.bluffproof-tx-*` file beside `target`. `create_new` fails on any existing
/// entry, a symlink included, so a name another process took in the meantime is skipped rather
/// than written through.
pub(super) fn create_staged_file(
    project: &ProjectRoot,
    target: &Path,
    counter: &mut usize,
) -> Result<(PathBuf, fs::File), std::io::Error> {
    loop {
        let candidate = staged_name(target, counter);
        match project.create_new(&candidate) {
            Ok(file) => return Ok((candidate, file)),
            Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
            Err(err) => return Err(err),
        }
    }
}

/// Renames `from` to `to` in one call that fails with `AlreadyExists` when `to` exists, so a file
/// another process put there is never replaced.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(super) fn rename_no_replace(
    project: &ProjectRoot,
    from: &Path,
    to: &Path,
) -> std::io::Result<()> {
    project
        .rename_no_replace(from, to)?
        .map_err(|err| no_replace_rename_error(from, err))
}

/// `renameat2` answers `EINVAL` on a file system without `RENAME_NOREPLACE` (`ENOSYS` on an old
/// kernel), `renameatx_np` answers `ENOTSUP`. The named error is `Unsupported`, never
/// `AlreadyExists`, which the caller retries with the next name.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(super) fn no_replace_rename_error(from: &Path, err: rustix::io::Errno) -> std::io::Error {
    use rustix::io::Errno;
    match err {
        Errno::INVAL | Errno::NOTSUP | Errno::NOSYS => no_replace_rename_unsupported(from, err),
        other => other.into(),
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(super) fn rename_no_replace(
    _project: &ProjectRoot,
    from: &Path,
    _to: &Path,
) -> std::io::Result<()> {
    Err(no_replace_rename_unsupported(
        from,
        "not available on this platform",
    ))
}

fn no_replace_rename_unsupported(from: &Path, cause: impl std::fmt::Display) -> std::io::Error {
    std::io::Error::new(
        ErrorKind::Unsupported,
        format!(
            "a hard link to {} failed and the file system has no rename that refuses to replace an existing name ({cause}), so the file is left unchanged. Move the project to a file system with hard links, then run the command again.",
            from.display()
        ),
    )
}

fn staged_name(target: &Path, counter: &mut usize) -> PathBuf {
    let parent = target.parent().unwrap_or_else(|| Path::new("."));
    let name = parent.join(format!(".bluffproof-tx-{}-{counter}", std::process::id()));
    *counter += 1;
    name
}

fn stage_new(
    project: &ProjectRoot,
    target: &Path,
    counter: &mut usize,
    source: &str,
) -> Result<PathBuf, std::io::Error> {
    let (staged, mut file) = create_staged_file(project, target, counter)?;
    if let Err(err) = file
        .write_all(source.as_bytes())
        .and_then(|()| file.flush())
    {
        let _ = project.remove_file(&staged);
        return Err(err);
    }
    Ok(staged)
}

/// Stages `source` beside `target` with the mode and extended attributes of `original`, which a
/// plain new file would drop.
pub(super) fn stage_replacement(
    project: &ProjectRoot,
    original: &fs::File,
    target: &Path,
    counter: &mut usize,
    source: &str,
) -> Result<PathBuf, std::io::Error> {
    let (staged, file) = create_staged_file(project, target, counter)?;
    if let Err(err) = fill_replacement(project, original, &staged, file, source, || {}) {
        let _ = project.remove_file(&staged);
        return Err(err);
    }
    Ok(staged)
}

/// Fills the staged file only through `file`, the handle `create_new` returned, and carries the
/// mode and extended attributes of `original` over descriptors. Nothing reopens the staged path,
/// so a symlink swapped in there is never followed. ACLs are not copied: every caller refuses a
/// file with an ACL first (`refuse_acl`).
pub(super) fn fill_replacement(
    project: &ProjectRoot,
    original: &fs::File,
    staged: &Path,
    mut file: fs::File,
    source: &str,
    created: impl FnOnce(),
) -> Result<(), std::io::Error> {
    use std::os::unix::fs::PermissionsExt;
    created();
    // Narrow the umask default to the original mode before the new contents land, keeping
    // owner write until the attributes are copied.
    let permissions = original.metadata()?.permissions();
    let mut writable = permissions.clone();
    writable.set_mode(writable.mode() | 0o200);
    file.set_permissions(writable)?;
    file.write_all(source.as_bytes())?;
    file.flush()?;
    copy_xattrs(original, &file)?;
    file.set_permissions(permissions)?;
    // An error of another kind, never `PermissionDenied`, so a swapped staged path stops the
    // transaction instead of falling back to an in-place write.
    if is_same_file(project.entry(staged)?, &file.metadata()?) {
        Ok(())
    } else {
        Err(staged_replaced(staged))
    }
}

fn staged_replaced(staged: &Path) -> std::io::Error {
    std::io::Error::other(format!(
        "staged file {} was replaced while it was being written, so the write stops. Check for another process writing in {}, then run the command again.",
        staged.display(),
        staged.parent().unwrap_or_else(|| Path::new(".")).display()
    ))
}

/// Copies every extended attribute of `original` to `staged`. An attribute that cannot be set is
/// tolerated only when `staged` already holds the same value (as `security.selinux` often does).
/// Failures are `ErrorKind::Other`, so a refused attribute never falls back to an in-place write.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(super) fn copy_xattrs(source: &fs::File, staged: &fs::File) -> Result<(), std::io::Error> {
    let names = listed_xattrs(source)?;
    for name in names.split(|&b| b == 0).filter(|name| !name.is_empty()) {
        copy_xattr(source, staged, name)?;
    }
    Ok(())
}

/// The names of the attributes of `source`, none where its file system has no attributes.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn listed_xattrs(source: &fs::File) -> Result<Vec<u8>, std::io::Error> {
    match xattr_names(source) {
        Ok(names) => Ok(names),
        Err(rustix::io::Errno::NOTSUP) => Ok(Vec::new()),
        Err(err) => Err(std::io::Error::other(format!(
            "cannot list its extended attributes ({err})"
        ))),
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn copy_xattr(source: &fs::File, staged: &fs::File, name: &[u8]) -> Result<(), std::io::Error> {
    use rustix::fs::{XattrFlags, fsetxattr};
    let refuse = |what: String| std::io::Error::other(what);
    let label = String::from_utf8_lossy(name);
    let value = xattr_value(source, name)
        .map_err(|err| refuse(format!("cannot read extended attribute {label} ({err})")))?;
    if let Err(err) = fsetxattr(staged, name, &value, XattrFlags::empty())
        && xattr_value(staged, name).ok().as_deref() != Some(value.as_slice())
    {
        return Err(refuse(format!(
            "extended attribute {label} cannot be copied to the regenerated file ({err}). Remove the attribute, run the command again, then restore it."
        )));
    }
    Ok(())
}

// rustix has no extended attribute calls on the other Unix systems, and `fs::copy` never carried
// them there either.
#[cfg(all(unix, not(any(target_os = "linux", target_os = "macos"))))]
fn copy_xattrs(_original: &fs::File, _staged: &fs::File) -> Result<(), std::io::Error> {
    Ok(())
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn xattr_names(file: &fs::File) -> rustix::io::Result<Vec<u8>> {
    loop {
        let mut names = vec![0; rustix::fs::flistxattr_query(file)?];
        match rustix::fs::flistxattr(file, &mut names[..]) {
            Ok(len) => {
                names.truncate(len);
                return Ok(names);
            }
            Err(rustix::io::Errno::RANGE) => {}
            Err(err) => return Err(err),
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn xattr_value(file: &fs::File, name: &[u8]) -> rustix::io::Result<Vec<u8>> {
    loop {
        let mut value = vec![0; rustix::fs::fgetxattr_query(file, name)?];
        match rustix::fs::fgetxattr(file, name, &mut value[..]) {
            Ok(len) => {
                value.truncate(len);
                return Ok(value);
            }
            Err(rustix::io::Errno::RANGE) => {}
            Err(err) => return Err(err),
        }
    }
}

/// Puts the saved bytes and mode back into a file that was written in place.
fn restore_backup(project: &ProjectRoot, backup: &FileBackup) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    let kept = |err: std::io::Error| {
        format!(
            "restoring {} (backup preserved at {}): {err}",
            backup.path.display(),
            backup.recovery.display()
        )
    };
    if backup.permissions.readonly() {
        let mut writable = backup.permissions.clone();
        writable.set_mode(writable.mode() | 0o200);
        project
            .open(&backup.path)
            .and_then(|file| file.set_permissions(writable))
            .map_err(kept)?;
    }
    // Overwrite before truncating so a restore that fails on its first write leaves the file as
    // it was rather than empty.
    let mut file = project.open_to_write(&backup.path).map_err(kept)?;
    file.write_all(&backup.bytes)
        .and_then(|()| file.set_len(backup.bytes.len() as u64))
        .and_then(|()| file.flush())
        .map_err(kept)?;
    file.set_permissions(backup.permissions.clone())
        .map_err(|err| format!("restoring permissions on {}: {err}", backup.path.display()))?;
    // The recovery copy is in the system's temporary directory, not in the project.
    let _ = fs::remove_file(&backup.recovery);
    Ok(())
}

pub(super) fn rollback_single_op(project: &ProjectRoot, op: RollbackOp) -> Result<(), String> {
    match op {
        RollbackOp::Created(path) => match project.remove_file(&path) {
            Ok(()) => Ok(()),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(()),
            Err(err) => Err(format!("removing {}: {err}", path.display())),
        },
        RollbackOp::StagedReplace { target, staged }
        | RollbackOp::StagedRemoval {
            original: target,
            staged,
        } => project.rename(&staged, &target).map_err(|err| {
            format!(
                "restoring {} from retained backup {}: {err}",
                target.display(),
                staged.display()
            )
        }),
        RollbackOp::InPlaceBackup(backup) => restore_backup(project, &backup),
        RollbackOp::Chmod { path, permissions } => project
            .open(&path)
            .and_then(|file| file.set_permissions(permissions))
            .map_err(|err| format!("restoring permissions on {}: {err}", path.display())),
    }
}

impl Drop for WriteTransaction {
    fn drop(&mut self) {
        if self.committed {
            return;
        }
        for err in self.rollback() {
            eprintln!("warning: rollback failed: {err}");
        }
    }
}

impl WriteTransaction {
    pub(super) fn new(project: ProjectRoot) -> Self {
        Self {
            project,
            seen: BTreeSet::new(),
            created_dirs: Vec::new(),
            ops: Vec::new(),
            stage_counter: 0,
            committed: false,
        }
    }

    pub(super) fn rollback(&mut self) -> Vec<String> {
        let mut errs = Vec::new();
        for op in self.ops.drain(..).rev() {
            if let Err(err) = rollback_single_op(&self.project, op) {
                errs.push(err);
            }
        }
        for dir in self.created_dirs.drain(..).rev() {
            let _ = self.project.remove_dir(&dir);
        }
        errs
    }

    fn next_recovery_path(&mut self, label: &str) -> PathBuf {
        let dir = std::env::temp_dir();
        let pid = std::process::id();
        loop {
            let idx = self.stage_counter;
            self.stage_counter += 1;
            let candidate = dir.join(format!("bluffproof-{label}-{pid}-{idx}.bak"));
            if !exists_or_symlink(&candidate) {
                return candidate;
            }
        }
    }

    fn create_dirs_for(&mut self, path: &Path) -> Result<(), String> {
        let created = self
            .project
            .create_parents(path)
            .map_err(|err| describe("creating the directory of", path, &err))?;
        self.created_dirs.extend(created);
        Ok(())
    }

    fn write_new_staged(&mut self, path: &Path, source: &str) -> Result<(), String> {
        self.write_new_staged_from(path, source, None)
    }

    fn write_new_staged_from(
        &mut self,
        path: &Path,
        source: &str,
        template: Option<&Path>,
    ) -> Result<(), String> {
        let temp_new = if let Some(template) = template {
            let original = self
                .project
                .open(template)
                .map_err(|err| describe("reading", template, &err))?;
            refuse_acl(template, &original)?;
            stage_replacement(
                &self.project,
                &original,
                path,
                &mut self.stage_counter,
                source,
            )
        } else {
            stage_new(&self.project, path, &mut self.stage_counter, source)
        }
        .map_err(writing(path))?;
        if let Err(err) = self.project.rename(&temp_new, path) {
            let _ = self.project.remove_file(&temp_new);
            return Err(format!("writing {}: {err}", path.display()));
        }
        if self.seen.insert(path.to_path_buf()) {
            self.ops.push(RollbackOp::Created(path.to_path_buf()));
        }
        Ok(())
    }

    fn write_new(&mut self, path: &Path, source: &str) -> Result<bool, String> {
        if exists_or_symlink(path) {
            return Ok(false);
        }
        self.create_dirs_for(path)?;
        self.write_new_staged(path, source)?;
        Ok(true)
    }

    /// Writes over a file whose directory allows no new names, after saving a copy elsewhere.
    pub(super) fn write_in_place_fallback(
        &mut self,
        path: &Path,
        source: &str,
        original: &fs::File,
    ) -> Result<(), String> {
        let meta = original.metadata().map_err(writing(path))?;
        if std::os::unix::fs::MetadataExt::nlink(&meta) > 1 {
            return Err(format!(
                "{} has other hard links and its directory is not writable, so it cannot be replaced without changing them. Make the directory writable or remove the extra links.",
                path.display()
            ));
        }
        let mut orig_bytes = Vec::new();
        let mut reader = original;
        reader
            .read_to_end(&mut orig_bytes)
            .map_err(|err| describe("reading", path, &err))?;
        let recovery = self.next_recovery_path("recovery");
        write_temp_file_raw(&recovery, &orig_bytes).map_err(writing(path))?;
        let opened = self
            .probe_space(source, orig_bytes.len())
            .and_then(|()| self.project.open_to_write(path));
        let mut file = opened.map_err(|err| {
            let _ = fs::remove_file(&recovery);
            writing(path)(err)
        })?;
        // Register the backup before the first byte changes so rollback restores the original,
        // and keeps the recovery copy whenever that restore fails.
        if self.seen.insert(path.to_path_buf()) {
            self.ops.push(RollbackOp::InPlaceBackup(FileBackup {
                path: path.to_path_buf(),
                bytes: orig_bytes,
                recovery,
                permissions: meta.permissions(),
            }));
        } else {
            let _ = fs::remove_file(&recovery);
        }
        file.write_all(source.as_bytes())
            .and_then(|()| file.set_len(source.len() as u64))
            .and_then(|()| file.flush())
            .map_err(writing(path))
    }

    /// Fails while nothing has changed yet when a longer file could not be written.
    fn probe_space(&mut self, source: &str, replaced: usize) -> std::io::Result<()> {
        if source.len() <= replaced {
            return Ok(());
        }
        let probe = self.next_recovery_path("probe");
        let written = write_temp_file_raw(&probe, source.as_bytes());
        let _ = fs::remove_file(&probe);
        written
    }

    fn write_if_changed(&mut self, path: &Path, source: &str) -> Result<(), String> {
        if read_optional(path)?.as_deref() == Some(source) {
            return Ok(());
        }
        self.create_dirs_for(path)?;
        let original = match self.project.open(path) {
            Ok(original) => original,
            Err(err) if err.kind() == ErrorKind::NotFound => {
                return self.write_new_staged(path, source);
            }
            Err(err) => return Err(describe("checking", path, &err)),
        };
        refuse_acl(path, &original)?;
        let staged = stage_replacement(
            &self.project,
            &original,
            path,
            &mut self.stage_counter,
            source,
        );
        match staged {
            Ok(staged) => self.replace_with(path, &staged),
            Err(err) if err.kind() == ErrorKind::PermissionDenied => {
                self.write_in_place_fallback(path, source, &original)
            }
            Err(err) => Err(writing(path)(err)),
        }
    }

    /// Moves the staged file to `path`, keeping what stood there for a rollback.
    pub(super) fn replace_with(&mut self, path: &Path, staged_new: &Path) -> Result<(), String> {
        let backup = match self.back_up_if_first(path) {
            Ok(backup) => backup,
            Err(err) => {
                let _ = self.project.remove_file(staged_new);
                return Err(err);
            }
        };
        if let Err(err) = self.project.rename(staged_new, path) {
            let _ = self.project.remove_file(staged_new);
            if let Some(backup) = backup {
                self.put_back(path, backup);
            }
            return Err(writing(path)(err));
        }
        if let Some((staged, _)) = backup {
            self.ops.push(RollbackOp::StagedReplace {
                target: path.to_path_buf(),
                staged,
            });
        }
        Ok(())
    }

    /// Backs `path` up unless this transaction already did.
    fn back_up_if_first(&mut self, path: &Path) -> Result<Option<(PathBuf, bool)>, String> {
        if !self.seen.insert(path.to_path_buf()) {
            return Ok(None);
        }
        self.backup_original(path).map(Some).map_err(|err| {
            self.seen.remove(path);
            describe("backing up", path, &err)
        })
    }

    /// Undoes the backup of a `path` that was not replaced after all.
    fn put_back(&mut self, path: &Path, (staged, hardlinked): (PathBuf, bool)) {
        let _ = if hardlinked {
            self.project.remove_file(&staged)
        } else {
            self.project.rename(&staged, path)
        };
        self.seen.remove(path);
    }

    fn backup_original(&mut self, path: &Path) -> std::io::Result<(PathBuf, bool)> {
        let project = self.project.clone();
        self.backup_original_with(
            path,
            |from, to| project.hard_link(from, to),
            |from, to| rename_no_replace(&project, from, to),
        )
    }

    /// Links `path` to a fresh `.bluffproof-tx-*` name beside it, and reports whether it was
    /// linked (`path` stays) or moved. `hard_link` never replaces an entry, so a name another
    /// process took is skipped. Without hard links, `path` is moved with a rename that refuses an
    /// existing name, and a taken name is skipped the same way. Where no such rename exists the
    /// backup fails, never falling back to a rename that could replace another file.
    pub(super) fn backup_original_with(
        &mut self,
        path: &Path,
        link: impl Fn(&Path, &Path) -> std::io::Result<()>,
        rename: impl Fn(&Path, &Path) -> std::io::Result<()>,
    ) -> std::io::Result<(PathBuf, bool)> {
        loop {
            let candidate = staged_name(path, &mut self.stage_counter);
            match link(path, &candidate) {
                Ok(()) => return Ok((candidate, true)),
                Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
                Err(_) => break,
            }
        }
        loop {
            let candidate = staged_name(path, &mut self.stage_counter);
            match rename(path, &candidate) {
                Ok(()) => return Ok((candidate, false)),
                Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
                Err(err) => return Err(err),
            }
        }
    }

    pub(super) fn remove_file(&mut self, path: &Path) -> Result<(), String> {
        match self.project.entry(path) {
            Ok(Entry::File { .. }) => {}
            Ok(Entry::Missing) => return Ok(()),
            Ok(_) => return Err(format!("{} is not a regular file", path.display())),
            Err(err) => return Err(describe("checking", path, &err)),
        }
        // Stage retired files under a same-directory name that keeps the inode, so rollback
        // preserves hard links and xattrs.
        let (staged, linked) = self
            .backup_original(path)
            .map_err(|err| describe("removing", path, &err))?;
        if linked && let Err(err) = self.project.remove_file(path) {
            let _ = self.project.remove_file(&staged);
            return Err(describe("removing", path, &err));
        }
        self.ops.push(RollbackOp::StagedRemoval {
            original: path.to_path_buf(),
            staged,
        });
        Ok(())
    }

    fn apply_installation(&mut self, installation: &agents::Installation) -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        for (path, content) in installation.write_targets() {
            self.write_if_changed(path, content)?;
        }
        if let Some(wrapper) = installation.wrapper_chmod_target() {
            let failed = |err| describe("setting permissions on", wrapper, &err);
            let file = self.project.open(wrapper).map_err(failed)?;
            let permissions = file.metadata().map_err(failed)?.permissions();
            self.ops.push(RollbackOp::Chmod {
                path: wrapper.to_path_buf(),
                permissions,
            });
            file.set_permissions(fs::Permissions::from_mode(0o755))
                .map_err(failed)?;
        }
        Ok(())
    }

    /// Keeps every change. A staged backup that cannot be removed is reported as an error, with
    /// its path, so the run does not exit 0 while leaving a stray copy behind.
    pub(super) fn commit(mut self) -> Result<(), String> {
        self.committed = true;
        let mut retained = Vec::new();
        for op in self.ops.drain(..) {
            let (path, removed) = match op {
                RollbackOp::StagedRemoval { staged, .. }
                | RollbackOp::StagedReplace { staged, .. } => {
                    let removed = self.project.remove_file(&staged);
                    (staged, removed)
                }
                RollbackOp::InPlaceBackup(backup) => {
                    let removed = fs::remove_file(&backup.recovery);
                    (backup.recovery, removed)
                }
                RollbackOp::Created(_) | RollbackOp::Chmod { .. } => continue,
            };
            if let Err(err) = removed {
                retained.push(format!("{}: {err}", path.display()));
            }
        }
        if retained.is_empty() {
            Ok(())
        } else {
            Err(format!(
                "changes committed, but these staged backups could not be removed:\n{}",
                retained.join("\n")
            ))
        }
    }
}

fn ensure_writable_parent(project: &ProjectRoot, path: &Path) -> Result<(), String> {
    let dir = project
        .existing_parent(path)
        .map_err(|err| describe("cannot create", path, &err))?;
    probe_writable(
        &dir,
        |probe| project.create_new(probe).map(drop),
        |probe| project.remove_file(probe),
    )
}

pub(super) fn probe_writable(
    dir: &Path,
    create: impl Fn(&Path) -> std::io::Result<()>,
    remove: impl Fn(&Path) -> std::io::Result<()>,
) -> Result<(), String> {
    let mut attempt = 0usize;
    loop {
        let probe = dir.join(format!(
            ".bluffproof-write-probe-{}-{attempt}",
            std::process::id()
        ));
        match create(&probe) {
            Ok(()) => {
                return remove(&probe).map_err(|err| {
                    format!(
                        "could not remove the write probe {}: {err}",
                        probe.display()
                    )
                });
            }
            Err(err) if err.kind() == ErrorKind::AlreadyExists => attempt += 1,
            Err(err) => {
                return Err(format!(
                    "directory {} is not writable: {err}",
                    dir.display()
                ));
            }
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::{preflight_file_size_limit, probe_file_size_limit};

    #[test]
    fn file_size_limit_preflight_and_probe_succeed_for_small_writes() {
        preflight_file_size_limit(0).expect("zero bytes");
        preflight_file_size_limit(16).expect("small limit check");
        probe_file_size_limit(16).expect("small probe");
    }
}
