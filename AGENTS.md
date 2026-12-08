# Verified Chord

This Rust crate is developing a verified model of Chord ring maintenance. Use Pamela Zave’s corrected Chord specification for protocol semantics, IronFleet for the refinement approach, and Verus for specifications and machine-checked proofs.

## Project assumptions

Keep the assumptions file up to date in the same change whenever a model, proof, or implementation introduces, changes, or removes an assumption. State what must hold, why it matters, and where it is encoded or relied on. [Project assumptions](ASSUMPTIONS.md)

## Chord protocol

- Chord maps a key to the first live node at or clockwise after its identifier on a circular identifier space. Finger tables speed up lookup. Successor lists provide fallback when immediate successors fail, and predecessor pointers help repair the ring. [Original Chord paper](https://pdos.csail.mit.edu/archive/6.824-2012/papers/stoica-chord.pdf)
- In corrected Chord, `join` obtains a successor list from an existing member near the joining node, `stabilize` refreshes successors and may adopt a closer successor, `rectify` updates the predecessor in response to notification, and `fail` removes a live member. Use Zave’s operation guards and initialization when modeling these transitions. [Zave, *Reasoning about Identifier Spaces: How to Make Chord Correct*, §§ III–IV](https://arxiv.org/abs/1610.01140)
- Zave’s inductive invariant combines `OneLiveSuccessor` and `SufficientPrincipals`. Every live member has at least one live successor-list entry, and at least `r + 1` principal members exist for successor lists of length `r`. A principal member is skipped by no adjacent pair in an extended successor list, which consists of a member followed by its successors. The eventual convergence theorem assumes that joins and failures cease and relies on the paper’s operating and progress assumptions. [Zave, §§ II, IV, and VII](https://arxiv.org/abs/1610.01140)
- The current models use `M = 63` identifier bits and `R = 3` successor-list entries. Each `RingPosition` identifies one logical node. `RingPosition::new` reduces raw values modulo `2^M`, so resolve collisions before admitting distinct nodes. When changing a guard or lemma, check wraparound and equal endpoints. The `between` predicate excludes the endpoints, and equal endpoints give a full turn containing every other position.

## IronFleet and the repository models

IronFleet starts with an abstract system specification, then defines a distributed protocol with host steps and network state, and finally implements the protocol as executable host code. TLA-style reasoning shows that protocol behaviors refine the abstract specification. Hoare-style proofs connect executable code to protocol steps. Establish invariants at initialization and prove that each permitted step preserves them. State scheduling, communication, and failure assumptions explicitly when proving liveness. [IronFleet paper, §§ 3–4](https://www.microsoft.com/en-us/research/wp-content/uploads/2015/10/ironfleet.pdf)

See the [repository guide](README.md#repository-guide) for the module layout and the [verification status](README.md#verification-status) for checked results and open proof obligations.

Update the README when a change affects what the project has achieved or what remains unproved or unimplemented. State the assumptions behind each guarantee and the scope of the implementation it covers.

When changing host semantics, inspect the corresponding `HostState::step` cases and proofs. Use the existing wraparound, rectify-dispatch, and request-sequence proofs as examples. Keep claims scoped to the model being verified. Eventual ring convergence requires a system-level model and progress assumptions.

## Verus workflow

- Put verified code inside `verus!` and import `vstd::prelude::*`. Use `spec fn` for mathematical definitions and transition predicates, `proof fn` for lemmas, and executable `fn` with `requires` and `ensures` for runtime behavior. Use ghost state for verification-only facts and `tracked` state when the proof needs ownership to be enforced. [Verus guide](https://verus-lang.github.io/verus/guide/)
- Parenthesize block expressions in `requires` and `ensures` lists. For example, write `({ let valid = predicate(); valid }),`. Verus Analyzer can parse a bare block as the function body even when Verus accepts the contract.
- Preserve the property when fixing a proof. Add a lemma, assertion, or narrowly scoped unfolding when the solver needs a missing fact. Keep any change to trusted assumptions or public contracts explicit.
- Use Verus `0.2026.10.18.7d82994` and Rust `1.99.1` for the documented setup. [`Cargo.toml`](Cargo.toml) pins `vstd` to `0.0.0-2026-10-18-0147` and pins `verus_temporal_logic` to a Git revision. Keep the Verus toolchain and the direct and patched `vstd` versions compatible when upgrading.
- Run `cargo fmt` from the crate root after changing Rust code.

Run these commands from the crate root. [Verus Cargo guide](https://verus-lang.github.io/verus/guide/cargo_verus.html)

```powershell
cargo verus verify   # Check the proofs.
cargo build          # Compile the Rust library.
cargo verus build    # Check the proofs and compile the library.
```

# Miscellaneous

When retrieving an item from a spec or ghost map, use the syntax `map.index(key)` instead of `map[key]`.

Put parentheses around implies ... by blocks, e.g. `(implies { ... } by { ... })`
