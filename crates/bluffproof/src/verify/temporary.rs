//! Private directories for one run. They are removed when the run ends, also by a signal.

use std::io::{self, ErrorKind};
#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::{env, fs};

static NEXT_ID: AtomicUsize = AtomicUsize::new(1);
/// Every directory that a signal has to remove, because it ends the process without `Drop`.
static ACTIVE: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

fn active() -> MutexGuard<'static, Vec<PathBuf>> {
    ACTIVE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Removes every directory of this run. The process has to end while the result is held: until
/// then no thread can create another one.
#[cfg(unix)]
pub(super) fn remove_all() -> MutexGuard<'static, Vec<PathBuf>> {
    let directories = active();
    remove_each(&directories);
    directories
}

/// Removes what it can. A directory that stays does not keep the others.
#[cfg(unix)]
fn remove_each(directories: &[PathBuf]) {
    for directory in directories {
        // A program that was killed just now can still finish writing a file.
        for _ in 0..20 {
            match fs::remove_dir_all(directory) {
                Err(err) if err.kind() != ErrorKind::NotFound => {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                _ => break,
            }
        }
    }
}

pub(crate) struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    /// Creates a private directory. A name that exists is never reused: a run that was killed
    /// leaves its directory behind, and its process ID can come back.
    pub(crate) fn new(prefix: &str) -> Result<Self, String> {
        let mut attempts = 0;
        loop {
            let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
            let path = env::temp_dir().join(format!("{prefix}-{}-{id}", std::process::id()));
            attempts += 1;
            match Self::at(path.clone()) {
                Ok(guard) => return Ok(guard),
                Err(err) if err.kind() == ErrorKind::AlreadyExists && attempts < 1000 => {}
                Err(err) => {
                    return Err(format!(
                        "failed creating temp dir {}: {err}",
                        path.display()
                    ));
                }
            }
        }
    }

    /// Creates `path`, which must not exist, for this user only.
    pub(super) fn at(path: PathBuf) -> io::Result<Self> {
        #[cfg_attr(not(unix), expect(unused_mut))]
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        let mut directories = active();
        builder.create(&path)?;
        directories.push(path.clone());
        Ok(Self { path })
    }

    pub(crate) fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
        active().retain(|directory| *directory != self.path);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn a_directory_that_cannot_be_removed_does_not_keep_the_others() {
        let base = tempfile::tempdir().expect("directory");
        let [gone, stays, full] = ["gone", "stays", "full"].map(|name| base.path().join(name));
        // Nobody can remove a file as a directory, not even root.
        fs::write(&stays, "text").expect("file");
        fs::create_dir_all(full.join("inner")).expect("directory");
        fs::write(full.join("inner/file"), "text").expect("file");
        remove_each(&[gone.clone(), stays.clone(), full.clone()]);
        assert!(!gone.exists() && stays.exists() && !full.exists());
    }

    #[test]
    fn directories_of_a_killed_run_are_passed_over() {
        let prefix = "bluffproof-left-behind";
        let next = NEXT_ID.load(Ordering::Relaxed);
        let left: Vec<PathBuf> = (next..next + 50)
            .map(|id| env::temp_dir().join(format!("{prefix}-{}-{id}", std::process::id())))
            .collect();
        for path in &left {
            fs::create_dir(path).expect("left behind");
        }
        let fresh = TempDirGuard::new(prefix);
        for path in &left {
            fs::remove_dir(path).expect("clean up");
        }
        assert!(!left.contains(&fresh.expect("a new directory").path().to_path_buf()));
    }
}
