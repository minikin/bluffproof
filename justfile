default: verify-specs

install-cli:
    cargo install --locked --path crates/bluffproof

verify-specs:
    ./scripts/verify-specs.sh

verify-examples:
    ./scripts/verify-examples.sh

pr-comment:
    ./scripts/verify-specs.sh --format pr-comment

fmt:
    cargo fmt --check

lint:
    cargo clippy --workspace --all-targets --all-features -- -D warnings
    ./node_modules/.bin/tsc --noEmit

doc:
    RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps

# Write a release's version everywhere and date the CHANGELOG:
# just release-prep 0.2.0 (the date defaults to today). Prints what is left.
release-prep VERSION DATE="":
    bash scripts/release/prep.sh {{quote(VERSION)}} {{ if DATE == "" { "" } else { quote(DATE) } }}

# The release-prep script's tests, and shellcheck when it is installed.
release-test:
    bash scripts/release/test.sh
    if command -v shellcheck > /dev/null; then shellcheck -x scripts/release/*.sh; fi

# Run the Rust tests, and fail when a function edited since BASE is complex and untested:
# just crap (the base defaults to origin/main).
crap BASE="origin/main":
    ./scripts/crap.sh {{quote(BASE)}}

# Check the Rust dependencies for known vulnerabilities, yanked versions and licenses.
deny:
    cargo deny --locked --workspace check

check: fmt lint doc release-test verify-specs
