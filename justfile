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

check: fmt lint doc verify-specs
