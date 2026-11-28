# Verified Chord

A Rust library with Verus verification enabled. The initial `max_id` function
in `src/lib.rs` demonstrates executable code with a verified postcondition.

## Prerequisites

Install Rust through rustup and put `verus` and `cargo-verus` on your PATH.
This project starts with Verus `0.2026.10.18.7d82994` and its matching
`vstd` version, pinned in `Cargo.toml`. The local setup uses Rust 1.99.1.
When upgrading Verus, update the matching `vstd` dependency as well.

## Development

```powershell
# Check all proofs.
cargo verus verify

# Compile the Rust library (does not check proofs).
cargo build

# Check proofs and compile together.
cargo verus build
```

Add implementation and proof modules under `src/` and declare them in
`src/lib.rs`. Import `vstd::prelude::*` and use `verus! { ... }` for verified
code. Open this folder in VS Code with the Verus Analyzer extension for IDE
support.

See the [Verus Cargo guide](https://verus-lang.github.io/verus/guide/cargo_verus.html)
and [Verus tutorial](https://verus-lang.github.io/verus/guide/).
