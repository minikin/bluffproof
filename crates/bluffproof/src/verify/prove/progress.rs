//! A line in the terminal that says what `prove` does now. A pipe or a file never gets it.

use std::fmt::Write as _;
use std::path::PathBuf;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant, SystemTime};

use super::super::lake_outputs::files_under;
use crate::output;

/// The longest line, also in a wide terminal.
const WIDTH: usize = 79;
const REDRAW: Duration = Duration::from_millis(250);

#[derive(Default)]
struct State {
    step: Option<Step>,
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
        Self::on(wanted && output::is_terminal(), output::replace_line, width)
    }

    /// `replace` shows a text in place of the last one, and `width` gives the columns there are.
    fn on(
        shown: bool,
        replace: impl Fn(&str) + Send + 'static,
        width: impl Fn() -> usize + Send + 'static,
    ) -> Self {
        if !shown {
            return Self(None);
        }
        let shared = Arc::new(Shared::default());
        let drawer = {
            let shared = Arc::clone(&shared);
            thread::spawn(move || draw(&shared, replace, width))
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

fn draw(shared: &Shared, replace: impl Fn(&str), width: impl Fn() -> usize) {
    let mut state = shared.lock();
    while !state.ended {
        if let Some(step) = &state.step {
            let line = line(
                &step.text,
                step.started.elapsed(),
                built(step).as_ref(),
                width(),
            );
            replace(&line);
        }
        state = (shared.changed.wait_timeout(state, REDRAW))
            .unwrap_or_else(PoisonError::into_inner)
            .0;
    }
    replace("");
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

/// One column stays free, because a full line wraps in some terminals.
fn width() -> usize {
    output::columns().map_or(WIDTH, |columns| WIDTH.min(columns - 1))
}

/// The columns of a character. Those outside ASCII may take two.
fn columns(ch: char) -> usize {
    if ch.is_ascii() { 1 } else { 2 }
}

/// The start of `text` that fits in `width` columns.
fn cut(text: &str, width: usize) -> &str {
    let mut used = 0;
    let end = text.char_indices().find(|&(_, ch)| {
        used += columns(ch);
        used > width
    });
    end.map_or(text, |(at, _)| &text[..at])
}

fn line(text: &str, elapsed: Duration, built: Option<&(usize, String)>, width: usize) -> String {
    let mut end = String::new();
    if let Some((count, last)) = built {
        let _ = write!(end, ", {count} built, last {last}");
    }
    let _ = write!(end, " ({} s)", elapsed.as_secs());
    let whole = format!("{text}{end}");
    if cut(&whole, width) == whole {
        return whole;
    }
    let end = format!("...{end}");
    let kept = width.saturating_sub(end.chars().map(columns).sum());
    cut(&format!("{}{end}", cut(text, kept)), width).to_owned()
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::mpsc;

    use super::*;

    #[test]
    fn a_line_never_wraps_and_keeps_its_time() {
        let seconds = Duration::from_secs(12);
        assert_eq!(
            line("Starting Lean", seconds, None, WIDTH),
            "Starting Lean (12 s)"
        );
        let built = (3, "Specs.Low".to_owned());
        assert_eq!(
            line("Building", seconds, Some(&built), WIDTH),
            "Building, 3 built, last Specs.Low (12 s)"
        );
        let long = line(&"a".repeat(200), seconds, None, WIDTH);
        assert_eq!(long.chars().count(), WIDTH);
        assert!(long.ends_with("... (12 s)"), "{long}");
        let built = (3, "x".repeat(200));
        assert_eq!(line("a", seconds, Some(&built), WIDTH).len(), WIDTH);
        assert_eq!(
            line("Building what the specs import", seconds, None, 24),
            "Building what ... (12 s)"
        );
        // A character of an unknown width counts as two columns.
        assert_eq!(line("規則規則規則", seconds, None, 14), "規則... (12 s)");
        for width in 0..12 {
            assert!(line("Starting Lean", seconds, None, width).len() <= width);
        }
    }

    #[test]
    fn output_that_is_no_terminal_gets_nothing() {
        let (sender, lines) = mpsc::channel();
        let progress = Progress::on(
            false,
            move |line| sender.send(line.to_owned()).expect("a reader"),
            || WIDTH,
        );
        progress.step("Starting Lean");
        progress.build("Building", Vec::new());
        assert!(!progress.is_shown() && !Progress::new(false).is_shown());
        drop(progress);
        assert_eq!(lines.iter().count(), 0);
    }

    #[test]
    fn a_terminal_sees_each_step_and_the_modules_that_were_built() {
        let build = tempfile::tempdir().expect("build directory");
        let now = SystemTime::now();
        let minute = Duration::from_secs(60);
        let touch = |name: &str, time: SystemTime| {
            let path = build.path().join(name);
            fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
            let file = fs::File::create(&path).expect("create file");
            file.set_modified(time).expect("set the time");
        };
        touch("Specs/Earlier.olean", now - minute);
        touch("Specs/Deep/Last.olean", now + 3 * minute);
        touch("Specs/First.olean", now + 2 * minute);
        touch("Specs/Deep/Last.trace", now + 4 * minute);

        let (sender, lines) = mpsc::channel();
        let progress = Progress::on(
            true,
            move |line| sender.send(line.to_owned()).expect("a reader"),
            || WIDTH,
        );
        assert!(progress.is_shown());
        // The line is drawn again and again, so the time in it can differ.
        let wait_for = |start: &str| {
            let is_wanted = |line: &String| line.starts_with(start) && line.ends_with(" s)");
            let mut next = std::iter::from_fn(|| lines.recv_timeout(minute).ok());
            assert!(next.any(|line| is_wanted(&line)), "no line {start:?}");
        };
        progress.step("Checking the Lean sources");
        wait_for("Checking the Lean sources (");
        let missing = build.path().join("missing");
        progress.build("Building", vec![missing.clone(), build.path().to_owned()]);
        wait_for("Building, 2 built, last Specs.Deep.Last (");
        progress.build("Building", vec![missing]);
        wait_for("Building (");
        drop(progress);
        assert_eq!(lines.iter().last().as_deref(), Some(""));
    }
}
