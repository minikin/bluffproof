//! A line in the terminal that says what `prove` does now. A pipe or a file never gets it.

use std::fmt::Write as _;
use std::path::PathBuf;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant, SystemTime};

use super::super::lake_outputs::files_under;
use crate::output;

/// The longest line, so that it does not wrap in a terminal of the usual width.
const WIDTH: usize = 79;
const REDRAW: Duration = Duration::from_millis(250);

#[derive(Default)]
struct State {
    step: Option<Step>,
    drawn: bool,
    ended: bool,
}

struct Step {
    text: String,
    started: Instant,
    /// Where Lake writes modules during this step, with the time it began.
    builds: Option<(Vec<PathBuf>, SystemTime)>,
}

#[derive(Default)]
struct Shared {
    state: Mutex<State>,
    changed: Condvar,
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

/// Without a terminal it does nothing.
pub(super) struct Progress(Option<(Arc<Shared>, Option<JoinHandle<()>>)>);

impl Progress {
    pub(super) fn new(wanted: bool) -> Self {
        if !wanted || !output::is_terminal() {
            return Self(None);
        }
        let shared = Arc::new(Shared::default());
        let drawer = {
            let shared = Arc::clone(&shared);
            thread::spawn(move || draw(&shared))
        };
        Self(Some((shared, Some(drawer))))
    }

    pub(super) fn is_shown(&self) -> bool {
        self.0.is_some()
    }

    pub(super) fn step(&self, text: impl Into<String>) {
        self.set(text.into(), None);
    }

    /// A step in which Lake writes modules to `directories`.
    pub(super) fn build(&self, text: impl Into<String>, directories: Vec<PathBuf>) {
        self.set(text.into(), Some((directories, SystemTime::now())));
    }

    fn set(&self, text: String, builds: Option<(Vec<PathBuf>, SystemTime)>) {
        let Some((shared, _)) = &self.0 else { return };
        shared.lock().step = Some(Step {
            text,
            started: Instant::now(),
            builds,
        });
        shared.changed.notify_all();
    }

    /// Runs `print`, which writes lines that stay, without the line of this type in their way.
    pub(super) fn print(&self, print: impl FnOnce()) {
        let Some((shared, _)) = &self.0 else {
            return print();
        };
        let mut state = shared.lock();
        erase(&mut state);
        print();
    }
}

impl Drop for Progress {
    fn drop(&mut self) {
        let Some((shared, drawer)) = &mut self.0 else {
            return;
        };
        shared.lock().ended = true;
        shared.changed.notify_all();
        if let Some(drawer) = drawer.take() {
            let _ = drawer.join();
        }
    }
}

fn erase(state: &mut State) {
    if std::mem::take(&mut state.drawn) {
        output::replace_line("");
    }
}

fn draw(shared: &Shared) {
    let mut state = shared.lock();
    while !state.ended {
        if let Some(step) = &state.step {
            let line = line(&step.text, step.started.elapsed(), built(step).as_ref());
            output::replace_line(&line);
            state.drawn = true;
        }
        state = (shared.changed.wait_timeout(state, REDRAW))
            .unwrap_or_else(PoisonError::into_inner)
            .0;
    }
    erase(&mut state);
}

/// How many modules Lake has written since the step began, and the last one.
fn built(step: &Step) -> Option<(usize, String)> {
    let (directories, since) = step.builds.as_ref()?;
    let mut count = 0;
    let mut last = None;
    for directory in directories {
        for path in files_under(directory, |_| true).unwrap_or_default() {
            let time = path.metadata().and_then(|meta| meta.modified());
            let Some(time) = time.ok().filter(|time| time >= since) else {
                continue;
            };
            if path.extension().is_some_and(|kind| kind == "olean") {
                count += 1;
                let module = path.with_extension("");
                let module = module.strip_prefix(directory).unwrap_or(&module);
                let name = module.to_string_lossy().replace('/', ".");
                last = last.max(Some((time, name)));
            }
        }
    }
    last.map(|(_, name)| (count, name))
}

fn line(text: &str, elapsed: Duration, built: Option<&(usize, String)>) -> String {
    let mut end = String::new();
    if let Some((count, last)) = built {
        let _ = write!(end, ", {count} built, last {last}");
    }
    let _ = write!(end, " ({} s)", elapsed.as_secs());
    let mut line = format!("{text}{end}");
    let length = line.chars().count();
    if length > WIDTH {
        let kept = WIDTH.saturating_sub(end.chars().count() + 3);
        line = text.chars().take(kept).collect::<String>() + "..." + &end;
        line = line.chars().take(WIDTH).collect();
    }
    line
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_line_never_wraps_and_keeps_its_time() {
        let seconds = Duration::from_secs(12);
        assert_eq!(line("Starting Lean", seconds, None), "Starting Lean (12 s)");
        let built = (3, "Specs.Low".to_owned());
        assert_eq!(
            line("Building", seconds, Some(&built)),
            "Building, 3 built, last Specs.Low (12 s)"
        );
        let long = line(&"ä".repeat(200), seconds, None);
        assert_eq!(long.chars().count(), WIDTH);
        assert!(long.ends_with("... (12 s)"), "{long}");
        let built = (3, "x".repeat(200));
        assert_eq!(line("a", seconds, Some(&built)).chars().count(), WIDTH);
    }

    #[test]
    fn output_that_is_no_terminal_gets_nothing() {
        let progress = Progress::new(false);
        progress.step("Starting Lean");
        let mut printed = false;
        progress.print(|| printed = true);
        assert!(printed && !progress.is_shown());
    }
}
