# Verified Chord

A Verus model of Chord ring maintenance, written in Rust.

## Repository guide

1. Start with [`HostState::step`](src/hosts.rs) for the local transitions and
   packet dispatch. [`ring.rs`](src/ring.rs) defines the shared identifier space
   and clockwise ordering.
2. Read the [system model](src/system.rs) for how host steps compose with the
   network, what makes a trace valid, and how appendages reach the ring through
   best successors.
3. See the [system invariant](src/system/invariant.rs) for live successors,
   principal members, and the extended successor-list properties. The
   [convergence proof](src/system/convergence.rs) defines ideal ring states
   and proves eventual idealness under the convergence assumptions.

## Verification status

- Verus checks the [host proofs](src/hosts/proofs.rs), including request-ID
  monotonicity and transition scenarios for join, stabilize, and rectify. A
  [system lemma](src/system/proofs.rs) connects changes to registered hosts to
  valid host steps.
- Verus checks that Zave's invariant implies `NoDuplicates` and
  `OrderedSuccessorLists` for fixed-length lists, and implies `AtLeastOneRing`,
  `AtMostOneRing`, `OrderedRing`, and `ConnectedAppendages`.
  [Successor-list proofs](src/system/invariant.rs) · [Ring proofs](src/system/topology.rs)
- Verus checks initialization from `SpecState::init`, preservation for joins
  with valid registered keys, and preservation for non-join steps when
  list-changing stabilization replies carry the current successor list of a
  live peer. Preservation for unrestricted stabilization replies remains open.
  [Preservation proof](src/system/preservation.rs) ·
  [Proof obligations](TODO.md) · [Project assumptions](ASSUMPTIONS.md)
- Verus checks that each rectify trigger is handled at most once and that,
  after membership stabilizes, eventually every predecessor installed by
  rectification is live. [Rectification proof](src/system/convergence/rectification.rs)
- Verus checks that a valid, fair execution with stable membership eventually
  reaches and stays in an ideal state under the documented preservation
  assumptions. The proof establishes live first successors, correct first
  successors and predecessors, and then correct successor-list tails.
  [Convergence proof](src/system/convergence.rs) · [Successor-list convergence](src/system/convergence/successor_lists.rs)
- The [in-memory runner](src/implementation/runner.rs) constructs a four-node
  ring whose initial state satisfies `SpecState::init`. It runs maintenance in
  round-robin order and routes queued packets through the driver. It defers
  unhandled notifications for busy hosts and schedules request-specific
  timeouts using the driver's membership state. It prioritizes both types of
  stabilization reply before processing other work. Each runner step refines
  an action-labeled system step and satisfies `next_non_join_with_current_replies`.
- The [bounded round proof](src/implementation/runner/progress.rs) verifies
  that the normal scheduler completes a round from the four-node bootstrap
  with arbitrary in-range predecessors. With counter and storage capacity,
  every host takes a real `StartStabilize` step, every send is handled or
  discarded, and all pending exchanges clear within 36 steps. A completed
  round reestablishes the conditions for the next round.
- `Runner::run_rounds` proves bounded progress from the same bootstrap across
  any requested number of rounds covered by the capacity budget. Its ghost
  trace records variable-length round boundaries, a stabilization start for
  each member in each round, and next-edge dispatch for sends to live
  recipients. A separate proof uses prefixes of one abstract execution
  with arbitrarily many certified rounds to derive both fairness premises and invoke
  `protocol_convergence`. That infinite premise requires continued stepping
  and inexhaustible capacity. The current runner provides finite prefixes.
  [Repeated rounds](src/implementation/runner/progress.rs) · [Fairness proof](src/system/convergence/rounds.rs)
- The [bounded recovery demonstration](src/implementation/runner/recovery.rs)
  starts with one incorrect predecessor. It checks that the first maintenance
  turn repairs the ring and that every state through the remaining rounds is
  ideal. Verus checks the successful trace for valid steps, stable membership,
  dispatch of every send, and a successful stabilization start for each host
  in each round.
- The [membership-aware runner](src/implementation/runner/membership.rs)
  handles registration, join, and guarded failure between serial rounds.
  Rounds supply next-edge dispatch for sends to live recipients and a
  stabilization start for each live member. For any recorded receipt in a
  prefix from bootstrap, Verus checks that either type of stabilization reply
  cites the immediately preceding send of the same packet and carries the
  live sender's current successor list at receipt. The proof covers prefixes
  with arbitrary accepted membership changes between rounds. After the last
  membership change, `MembershipRunner::run_until_ideal` certifies an ideal
  ring within `n(2n + 1) + 2(R - 1) + 1` rounds, where `n` counts registered positions,
  including dead hosts. The caller supplies counter and storage capacity for
  the run. Later completed rounds preserve idealness while membership remains
  fixed. [Bounded convergence proof](src/system/convergence/bounded.rs) ·
  [Project assumptions](ASSUMPTIONS.md) ·
  [Abstract convergence after membership stabilizes](src/system/convergence/membership.rs)

See [TODO.md](TODO.md) for tracked model gaps.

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

For VS Code support, open this folder with the Verus Analyzer extension. If the
extension needs an explicit path to your Verus binary, set
`verus-analyzer.verus.binary` in your VS Code user settings.

See the [Verus Cargo guide](https://verus-lang.github.io/verus/guide/cargo_verus.html)
and [Verus tutorial](https://verus-lang.github.io/verus/guide/).
