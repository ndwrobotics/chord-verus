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
- Verus checks `OneLiveSuccessor` on every valid labeled trace. Both stabilization
  reply handlers require at least one live entry in the list they would install.
  Verus also checks initialization, join preservation, and full non-join
  preservation when list-changing replies carry the current successor list of
  a live peer. `SufficientPrincipals` preservation for earlier snapshots remains open.
  [Preservation proof](src/system/preservation.rs) · [Proof obligations](TODO.md)
- Verus checks that each rectify trigger is handled at most once and that,
  after membership stabilizes, eventually every predecessor installed by
  rectification is live. [Rectification proof](src/system/convergence/rectification.rs)
- Verus checks that a valid, fair execution with stable membership eventually
  reaches and stays in an ideal state under the documented preservation
  assumptions. The proof establishes live first successors, correct first
  successors and predecessors, and then correct successor-list tails.
  [Convergence proof](src/system/convergence.rs) · [Successor-list convergence](src/system/convergence/successor_lists.rs)
- `synchronous_protocol_convergence` derives those fairness and preservation
  premises from a valid trace scheduled in logical ticks. It proves that the
  ring eventually reaches and stays in an ideal state once membership stops
  changing. The guarantee is for modeled logical traces. Packet and
  stabilization deadlines and the additional responder isolation apply from
  initialization, including before membership stabilizes. Other hosts may act
  between a stabilization reply's send and handling. A checked example handles
  a reply two ticks after its send, with an unrelated stabilization start in
  between.
  A corollary derives stable membership once membership losses cease, using
  the finite identifier space to bound later joins. [Timed model and proof](src/system/convergence/synchronous.rs) ·
  [Trace example](src/system/convergence/synchronous/example.rs) ·
  [Membership corollary](src/system/convergence/synchronous/membership.rs) ·
  [Scheduler assumptions](ASSUMPTIONS.md#synchronous-network-and-scheduler)
- The in-memory Driver regression checks a finite schedule of eight maintenance
  rounds. It starts with an incorrect predecessor and checks repair, failure
  and rejoin, and maintenance after repair. It observes a two-tick maximum
  dispatch delay, checks 28-tick stabilization windows for the initial
  four-member rounds, and checks 48-tick windows across the full run for
  members that stay live in each window. Run it with
  `cargo test driver_meets_logical_deadlines_through_repair_and_rejoin`.
  [Driver regression](src/implementation/driver/tests.rs)
- Verus checks that the driver's bounded first-successor walk resolves a key to
  its unique live owner from any live start on an ideal ring.
  [Ownership specification](src/system/routing.rs) · [Driver lookup](src/implementation/driver/routing.rs)
- Verus checks that `Driver::snapshot_router` builds all `M` fingers for each
  live member and that finger lookup from any live start returns the same unique
  owner as successor lookup. The walk takes the highest usable cached finger or
  follows the immediate successor, with the same registered-position hop bound.
  The router borrows the ideal driver for repeated read-only queries. The cache
  is built eagerly with successor lookups. A regression exercises wraparound and
  reaches an exact key in 6 hops where successor lookup takes 111.
  [Finger cache and lookup](src/implementation/driver/routing/fingers.rs) ·
  [Chord routing algorithm](https://pdos.csail.mit.edu/archive/6.824-2012/papers/stoica-chord.pdf)
- The [in-memory driver](src/implementation/driver.rs) executes the original
  protocol transitions and checks each step against the action-labeled spec.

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
