#!/usr/bin/env python3
"""Fill index.html with the real output of the caught-bluff run and write
hero.html and caught-bluff-output.txt beside it.

    build.py <runs dir>

<runs dir> is what render.sh collects: unit.txt (`cargo test --lib`) and
parity.txt (`cargo test --test oracle_parity`) from the bluff crate, and
verify.txt (`bluffproof verify --require-suites`) when a bluffproof binary was
available. The counterexample is parsed from parity.txt. The two code panels
are read from the Lean spec and from bluff/lib.rs, and the badges come from
scripts/badges/render.py.
"""

import base64
import html
import importlib.util
import json
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
EXAMPLE = ROOT / "examples" / "rust-semver"

DROPPED = re.compile(
    r"^\s*(Compiling|Finished|Fresh|Downloading|Downloaded|Locking|Blocking|Checking) "
    r"|^proptest: (FileFailurePersistence|Saving|If this test)"
    r"|^cc [0-9a-f]{16,}"
    r"|^note: run with `RUST_BACKTRACE"
)
SCRATCH_PATH = re.compile(r"/(?:private/)?var/folders/\S+?/tmp\.[A-Za-z0-9]+|/tmp/tmp\.[A-Za-z0-9]+")


def condense(raw):
    """The run's own lines, minus build chatter, scratch paths, Cargo's
    warning about the unused `semver` dependency (the bluff does not call the
    crate), and the panic blocks proptest prints at each shrink step."""
    lines, skipping = [], False
    for line in raw.splitlines():
        if line.startswith("warning: unused dependency"):
            skipping = True
        if skipping:
            skipping = not re.match(r"^warning: `.*` \(.*\) generated \d+ warning", line)
            continue
        if DROPPED.match(line):
            continue
        line = SCRATCH_PATH.sub("$WORK", line)
        line = re.sub(r"^(thread '[^']*') \(\d+\)", r"\1", line)
        line = re.sub(r"^(\s*Running .*?) \(.*\)$", r"\1", line)
        lines.append(line)
    blocks = "\n".join(lines).split("\n\n")
    # proptest panics once per shrink step, then reports the shrunk case last.
    shrunk = {m.group(1) for b in blocks if (m := re.match(r"thread '([^']*)' panicked.*\nTest failed:", b))}
    kept = [
        b for b in blocks
        if not ((m := re.match(r"thread '([^']*)' panicked", b)) and m.group(1) in shrunk
                and "\nTest failed:" not in b)
    ]
    return re.sub(r"\n{3,}", "\n\n", "\n\n".join(kept)).strip("\n")


def test_lines(text):
    return re.findall(r"^test (\S+) \.\.\. (ok|FAILED)$", text, re.M)


def result_line(text):
    found = re.search(r"^test result: .*$", text, re.M)
    if found is None:
        raise SystemExit("no `test result` line in the run")
    return found.group(0)


def last_suite(text):
    """The output of the last test binary in `text`, from its `running N tests` line.
    `bluffproof verify` prints every suite of the workspace, the parity run last."""
    starts = [m.start() for m in re.finditer(r"^running [1-9]\d* tests?$", text, re.M)]
    if not starts:
        raise SystemExit("no `running N tests` line in the run")
    return text[starts[-1]:]


def oracle_verdict(requirement, candidate):
    """What the compiled Lean oracle answers for the shrunk input."""
    oracle = Path(os.environ.get("BLUFFPROOF_ORACLE_BIN") or (EXAMPLE / "formal" / ".lake" / "build" / "bin" / "bluffproof-oracle"))
    triple = lambda v: dict(zip(("major", "minor", "patch"), map(int, v.split("."))))
    request = json.dumps(
        {"spec": "semver-caret", "input": {"requirement": triple(requirement), "candidate": triple(candidate)}}
    )
    reply = subprocess.run([oracle], input=request + "\n", capture_output=True, text=True, check=True)
    return json.loads(reply.stdout)


def counterexample(parity):
    """Input, Lean's verdict and the bluff's verdict from the proptest failure.

    The input is proptest's shrunk case. Lean's verdict comes from asking the
    oracle again, and the bluff's is whichever side of the failed `assert_eq!`
    differs from it, so the order of `left` and `right` does not matter.
    """
    triple = r"SemverTriple\s*\{\s*major:\s*(\d+),\s*minor:\s*(\d+),\s*patch:\s*(\d+),?\s*\}"
    shrunk = re.search(
        r"minimal failing input: query = CaretQuery\s*\{\s*requirement: " + triple
        + r",\s*candidate: " + triple,
        parity,
    )
    final = parity[parity.find("Test failed:"):]
    verdict = r'Object \{"compatible": Bool\((true|false)\), "ordering": String\("(lt|eq|gt)"\)\}'
    sides = re.search(r"left: " + verdict + r"\s*\n\s*right: " + verdict, final)
    if shrunk is None or sides is None:
        raise SystemExit("no proptest counterexample in the run:\n" + parity[-3000:])
    nums = [int(n) for n in shrunk.groups()]
    requirement, candidate = ".".join(map(str, nums[:3])), ".".join(map(str, nums[3:]))
    as_verdict = lambda pair: {"compatible": pair[0] == "true", "ordering": pair[1]}
    left, right = as_verdict(sides.groups()[:2]), as_verdict(sides.groups()[2:])
    expected = oracle_verdict(requirement, candidate)
    if expected == left:
        actual = right
    elif expected == right:
        actual = left
    else:
        raise SystemExit(f"the oracle answers {expected}, neither side of the assertion: {left} / {right}")
    if actual == expected:
        raise SystemExit("the failed assertion shows no disagreement with the oracle")
    return {"requirement": requirement, "candidate": candidate, "oracle": expected, "rust": actual}


def render_test_line(name, status):
    cls = "green" if status == "ok" else "red"
    return f'test {html.escape(name)} ... <span class="{cls} bold">{status}</span>'


def render_result(line):
    """The verdict and counts of a `test result` line, without the zero
    counters and the timing, which caught-bluff-output.txt keeps."""
    cls = "green" if " ok." in line else "red"
    short = re.sub(r"; 0 ignored.*$", "", line)
    return f'<span class="{cls} bold">{html.escape(short)}</span>'


def unit_terminal(unit):
    tests = test_lines(unit)
    if not tests or any(status != "ok" for _, status in tests):
        raise SystemExit("the bluff's own unit tests must all pass")
    body = [f"running {len(tests)} tests"]
    body += [render_test_line(name.removeprefix("tests::"), status) for name, status in tests]
    body += ["", render_result(result_line(unit))]
    return "\n".join(body), len(tests)


def parity_terminal(run, verify):
    """The parity suite's lines. `run` is parity.txt, or verify.txt when
    `bluffproof verify` ran, so the panel shows what that command printed."""
    suite = last_suite(run)
    tests = sorted(test_lines(suite), key=lambda t: (t[1] == "FAILED", t[0]))
    shrunk = re.search(r"^minimal failing input:.*?^\}", suite, re.M | re.S)
    if not tests or shrunk is None:
        raise SystemExit("the parity run has no failing test")
    body = []
    if verify:
        report = [line for line in verify.splitlines() if line.startswith("bluffproof verify") or "[FAIL]" in line]
        for line in report[:3]:
            cls = "red" if "FAIL" in line else "dim"
            body.append(f'<span class="{cls} bold">{html.escape(line)}</span>')
        body.append("")
    body.append(f"running {len(tests)} tests")
    body += [render_test_line(name, status) for name, status in tests]
    block = re.sub(r"SemverTriple \{\s*(major: \d+,)\s*(minor: \d+,)\s*(patch: \d+,)\s*\}", r"SemverTriple { \1 \2 \3 }", shrunk.group(0))
    body += ["", f'<span class="red bold">{html.escape(block)}</span>', ""]
    body.append(render_result(result_line(suite)))
    return "\n".join(body)


def counter_card(found):
    expected, actual = found["oracle"], found["rust"]

    def verdict(v):
        return f'compatible = <b>{str(v["compatible"]).lower()}</b>, ordering = {v["ordering"]}'

    rows = [
        ("Input", "", f'requirement <b>^{found["requirement"]}</b>, candidate <b>{found["candidate"]}</b>', ""),
        ("Expected", "good", verdict(expected), "Lean oracle"),
        ("Actual", "bad", verdict(actual), "bluff/lib.rs"),
    ]
    out = []
    for name, kind, text, who in rows:
        tag = f'<span class="who">{who}</span>' if who else ""
        out.append(
            f'<div class="cx {kind}"><span class="cx-k">{name}</span>'
            f'<span class="cx-v"><span class="cx-t">{text}</span>{tag}</span></div>'
        )
    return "".join(out)


def function_source(path, header):
    """The lines of the function or definition starting at `header`, up to
    the next blank line, with their common indent removed."""
    lines = path.read_text().splitlines()
    start = next(i for i, line in enumerate(lines) if line.lstrip().startswith(header))
    end = start
    while end < len(lines) and lines[end].strip():
        end += 1
    block = lines[start:end]
    indent = len(block[0]) - len(block[0].lstrip())
    return [line[indent:] for line in block]


def code_panel(lines, hot=None):
    rows = []
    for line in lines:
        cls = "dl hot" if hot and hot in line else "dl"
        rows.append(f'<div class="{cls}"><code>{html.escape(line) or " "}</code></div>')
    return "".join(rows)


def badges():
    spec = importlib.util.spec_from_file_location("render", ROOT / "scripts" / "badges" / "render.py")
    render = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(render)
    args = type("Args", (), {"ci": "passing", "version": None, "languages": None, "license": None})
    rendered = render.badges(args)
    out = []
    # CI is left out: a static image cannot follow the live workflow status.
    for name in ("crates", "languages", "license"):
        svg = rendered[name]
        dark = re.search(r"@media \(prefers-color-scheme:dark\)\{(.*?\})\}", svg)
        light_svg = svg[: dark.start()] + svg[dark.end():]
        dark_svg = svg[: dark.start()] + dark.group(1) + svg[dark.end():]
        for theme, doc in (("light", light_svg), ("dark", dark_svg)):
            data = base64.b64encode(doc.encode()).decode()
            out.append(f'<img class="pill-{theme}" alt="{name}" src="data:image/svg+xml;base64,{data}">')
    return "".join(out)


def output_file(runs, unit, parity, verify):
    parts = [
        "Captured by docs/assets/hero/render.sh from examples/rust-semver/bluff/lib.rs.",
        "$WORK is a temporary copy of the example with bluff/lib.rs as src/lib.rs.",
        "Build chatter, scratch paths and the repeated proptest shrink output are removed.",
        "",
        "$ cargo test --lib",
        condense(unit),
        "",
        "$ BLUFFPROOF_ORACLE_BIN=examples/rust-semver/formal/.lake/build/bin/bluffproof-oracle \\",
        "    cargo test --test oracle_parity",
        condense(parity),
    ]
    if verify:
        parts += ["", "$ bluffproof verify --require-suites", condense(verify)]
    return "\n".join(parts) + "\n"


def main(runs):
    runs = Path(runs)
    unit = runs.joinpath("unit.txt").read_text()
    parity = runs.joinpath("parity.txt").read_text()
    verify_path = runs / "verify.txt"
    verify = verify_path.read_text() if verify_path.exists() else ""

    unit_html, unit_count = unit_terminal(unit)
    run = verify or parity
    found = counterexample(last_suite(run))
    lean = function_source(EXAMPLE / "formal" / "Specs" / "SemverCaret.lean", "def matchesCaret")
    rust = function_source(EXAMPLE / "bluff" / "lib.rs", "fn caret_matches")
    test = function_source(EXAMPLE / "bluff" / "lib.rs", "fn caret_0_0_3_accepts_itself_and_rejects_a_minor_bump")

    page = HERE.joinpath("index.html").read_text()
    for key, value in {
        "UNIT": unit_html,
        "UNIT_COUNT": str(unit_count),
        "PARITY": parity_terminal(run, verify),
        "PARITY_CMD": "bluffproof verify --require-suites" if verify else "cargo test --test oracle_parity",
        "COUNTEREXAMPLE": counter_card(found),
        "TEST_CODE": code_panel(test),
        "LEAN": code_panel(lean, "patch == req.patch"),
        "RUST": code_panel(rust, "cand.minor == req.minor"),
        "BADGES": badges(),
    }.items():
        page = page.replace("{{" + key + "}}", value)
    HERE.joinpath("hero.html").write_text(page)
    HERE.joinpath("caught-bluff-output.txt").write_text(output_file(runs, unit, parity, verify))


if __name__ == "__main__":
    main(sys.argv[1])
