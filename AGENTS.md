# Verified Chord

This Rust crate is developing a verified model of Chord ring maintenance. Use Pamela Zave’s corrected Chord specification for protocol semantics, IronFleet for the refinement approach, and Verus for specifications and machine-checked proofs.

## Chord protocol

- Chord maps a key to the first live node at or clockwise after its identifier on a circular identifier space. Finger tables speed up lookup. Successor lists provide fallback when immediate successors fail, and predecessor pointers help repair the ring. [Original Chord paper](https://pdos.csail.mit.edu/archive/6.824-2012/papers/stoica-chord.pdf)
- In corrected Chord, `join` obtains a successor list from an existing member near the joining node, `stabilize` refreshes successors and may adopt a closer successor, `rectify` updates the predecessor in response to notification, and `fail` removes a live member. Use Zave’s operation guards and initialization when modeling these transitions. [Zave, *Reasoning about Identifier Spaces: How to Make Chord Correct*, §§ III–IV](https://arxiv.org/abs/1610.01140)
- Zave’s inductive invariant combines `OneLiveSuccessor` and `SufficientPrincipals`. Every live member has at least one live successor-list entry, and at least `r + 1` principal members exist for successor lists of length `r`. A principal member is skipped by no adjacent pair in an extended successor list, which consists of a member followed by its successors. The eventual convergence theorem assumes that joins and failures cease and relies on the paper’s operating and progress assumptions. [Zave, §§ II, IV, and VII](https://arxiv.org/abs/1610.01140)
- The current models use `M = 63` identifier bits and `K = 3` successor-list entries. `HostID::position` uses the low `M` bits, so distinct host IDs can share a position. When changing a guard or lemma, check wraparound and equal endpoints. The existing `between` predicate requires three strictly ordered, distinct positions in clockwise order.

## IronFleet and the repository models

IronFleet starts with an abstract system specification, then defines a distributed protocol with host steps and network state, and finally implements the protocol as executable host code. TLA-style reasoning shows that protocol behaviors refine the abstract specification. Hoare-style proofs connect executable code to protocol steps. Establish invariants at initialization and prove that each permitted step preserves them. State scheduling, communication, and failure assumptions explicitly when proving liveness. [IronFleet paper, §§ 3–4](https://www.microsoft.com/en-us/research/wp-content/uploads/2015/10/ironfleet.pdf)

| File | Current role |
| --- | --- |
| [`src/hosts.rs`](src/hosts.rs) | Relational host model with ring positions, successor lists, packet types, and a `Host::step` predicate over state and packets. |
| [`src/hosts_tla.rs`](src/hosts_tla.rs) | Host-local `verus-tla` model. `HostInput` selects a move, `host_result` gives the next state and optional sent packet for an enabled action, and `Host::step` relates the action to packet I/O. `temporal_spec` starts with a non-live host and permits stuttering under a fixed host-map snapshot. |
| [`src/system.rs`](src/system.rs) | Early system-specification sketch with a ghost history. |
| [`src/lib.rs`](src/lib.rs) | Crate root that declares the three modules. |

When changing shared host semantics, inspect the corresponding action and proofs in both host models. Use the existing wraparound and rectify-dispatch proofs as examples. Keep claims scoped to the model being verified. The host-local temporal spec allows an idle execution, so eventual ring convergence requires a system-level model and progress assumptions.

## Verus workflow

- Put verified code inside `verus!` and import `vstd::prelude::*`. Use `spec fn` for mathematical definitions and transition predicates, `proof fn` for lemmas, and executable `fn` with `requires` and `ensures` for runtime behavior. Use ghost state for verification-only facts and `tracked` state when the proof needs ownership to be enforced. [Verus guide](https://verus-lang.github.io/verus/guide/)
- Preserve the property when fixing a proof. Add a lemma, assertion, or narrowly scoped unfolding when the solver needs a missing fact. Keep any change to trusted assumptions or public contracts explicit.
- Use Verus `0.2026.10.18.7d82994` and Rust `1.99.1` for the documented setup. [`Cargo.toml`](Cargo.toml) pins `vstd` to `0.0.0-2026-10-18-0147` and pins `verus_temporal_logic` to a Git revision. Keep the Verus toolchain and the direct and patched `vstd` versions compatible when upgrading.

Run these commands from the crate root. [Verus Cargo guide](https://verus-lang.github.io/verus/guide/cargo_verus.html)

```powershell
cargo verus verify   # Check the proofs.
cargo build          # Compile the Rust library.
cargo verus build    # Check the proofs and compile the library.
```
