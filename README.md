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
4. Read the [driver contract](src/implementation/driver_contract.rs) for the
   initialization, atomic event, failure, network, and progress conditions.
   [`HostState::refine`](src/implementation/refinement.rs) maps an executable
   host to its protocol state.
   [`LocalDriver`](src/implementation/local_driver.rs) is the in-memory
   implementation. Its [proofs](src/implementation/local_driver/proofs.rs)
   show that its finite runs from bootstrap meet the refinement contract. The
   [project assumptions](ASSUMPTIONS.md#driver-refinement-contract) describe
   what the driver enforces and what convergence additionally requires.
5. [`NetworkNode`](src/implementation/network_node.rs) runs the TCP transport
   and maintenance loop on one node per process. The ghost
   [`NetworkDriver`](src/implementation/network_driver/network_driver.rs) defines
   the collective execution over node states and an explicit
   [implementation network](src/implementation/network_driver/network.rs).
   [`ImplementationState::refine`](src/implementation/network_driver/network_driver.rs)
   maps each global snapshot to a protocol `SpecState`. The
   [proofs](src/implementation/network_driver/proofs.rs) establish the theorem,
   and the [host adapters](src/implementation/network_driver/host_steps.rs)
   supply the local event facts.

## Verification status

- Verus checks the [host proofs](src/hosts/proofs.rs), including request-ID
  monotonicity and transition scenarios for join, stabilize, and rectify. A
  [system lemma](src/system/proofs.rs) connects changes to registered hosts to
  valid host steps.
- Verus checks that Zave's invariant implies `NoDuplicates` and
  `OrderedSuccessorLists` for fixed-length lists, and implies `AtLeastOneRing`,
  `AtMostOneRing`, `OrderedRing`, and `ConnectedAppendages`.
  [Successor-list proofs](src/system/invariant.rs) · [Ring proofs](src/system/topology.rs)
- Verus checks that every admitted `SpecExecution` preserves `OneLiveSuccessor`
  and `SufficientPrincipals` from bootstrap, including joins, rejoins, and
  guarded failures. A stabilization reply that changes a successor list must
  carry the current list of a live peer.
  [Preservation proof](src/system/preservation.rs) · [Project assumptions](ASSUMPTIONS.md)
- Verus checks that rectification installs only live predecessors once
  pre-stability notifications from departed senders and their pending queries
  have drained. [Rectification proof](src/system/convergence/rectification.rs)
- Verus checks that a valid execution with stable membership and bounded
  maintenance reaches and stays in an ideal state within `(8N² + 12) × G`
  global steps for `N` live nodes and a maintenance budget of `G` global steps. The proof establishes live first successors, correct first
  successors and predecessors, and then correct successor-list tails.
  [Convergence proof](src/system/convergence.rs) · [Successor-list convergence](src/system/convergence/successor_lists.rs)
- Verus checks that each recorded LocalDriver snapshot from bootstrap satisfies
  Zave's invariant and six corollaries. The driver checks reply freshness before
  committing list changes. Verus also checks that stable traces with
  a host maintenance budget of `H` calls and scheduling skew `S` reach
  ideality within `(8N² + 12) × N × S × H` driver calls. The liveness
  theorem applies through the end of a recorded run that meets the deadline.
  [LocalDriver safety](src/implementation/local_driver/proofs.rs) ·
  [LocalDriver liveness](src/implementation/local_driver/progress.rs) ·
  [Clock and service assumptions](ASSUMPTIONS.md#localdriver-clocks-and-liveness)
- Under bounded dispatch and successful stabilization in logical edges, and
  with a bound on the age of handled packets, Verus checks convergence after
  the last membership loss even when joins follow that loss. The convergence
  deadline starts when membership becomes stable. For a recording that meets
  these bounds, the LocalDriver theorem establishes the ideal snapshot and
  well-formed identifiers required to build a finger router.
  [Synchronous convergence](src/system/convergence/synchronous.rs) ·
  [LocalDriver timing proof](src/implementation/local_driver/synchronous.rs)
- On an ideal `LocalDriver` snapshot, Verus checks that the successor walk
  and cached finger routing return the same unique key owner. The router
  scans fingers in descending index order, checks clockwise progress, and
  bounds the number of hops by the number of registered positions. The cache
  borrows the driver for the duration of use.
  [Snapshot routing](src/implementation/local_driver/routing.rs)
- Verus checks that each successful TCP loop iteration returns one ghost
  step record, either a host action or a stutter, and retains send-occurrence
  witnesses through its queues.
  [`NetworkDriver::run_once`](src/implementation/network_driver/network_driver.rs)
  calls the scheduled node's executable event loop. `state_at` replays the
  resulting states and receipts from bootstrap. Each edge checks the host-loop
  contract, records any concrete send in the network state, and matches any
  dispatch to the same concrete packet at its earlier send occurrence.
  `NetworkDriver::is_valid` requires every prefix to be valid. The refinement
  theorem projects any valid driver trace to the raw packet model.
  [`NetworkDriver::refine_with_invariant`](src/implementation/network_driver/network_driver.rs)
  proves Zave's invariant and its six corollaries at every projected state when
  list-changing stabilization replies carry a live sender's current list.
  Loopback tests exercise the transport and local event loop.
  [TCP deployment assumptions](ASSUMPTIONS.md#tcp-deployment)

See [TODO.md](TODO.md) for tracked model gaps.

## What to review by hand

Verus checks the proof bodies throughout `network_driver`, as well as the
executable entry points and host adapters against their contracts. Human review
connects those checked contracts and theorems to the intended Chord deployment.

- **Model and theorem statements.** Check what the model accepts as a valid
  bootstrap, host step, and packet receipt. Check that the host and system
  refinement maps preserve the state relevant to the claim, and read each
  theorem's preconditions and conclusion.
  [Host refinement](src/implementation/refinement.rs) ·
  [Receipt model](src/implementation/network_driver/local_trace.rs) ·
  [System model and theorems](src/implementation/network_driver/network_driver.rs)
- **Trusted runtime boundary.** Review the external socket code and its
  contracts for TCP, frame encoding and decoding, the clock, and endpoint
  configuration. Review that the Rust launcher supplies the agreed member table
  and calls the verified node loop.
  [Socket code](src/implementation/network_node/socket.rs) ·
  [Launcher](src/bin/chord-node.rs)
- **Deployment and theorem premises.** Justify that the real node calls can be
  represented by one global trace that preserves each node's call order and
  links every dispatched packet to its actual send occurrence. The invariant
  theorem additionally requires list-changing stabilization replies to carry
  the sender's current list while the sender is live. The convergence theorem
  also requires stable membership and bounded packet dispatch, stabilization,
  timeout retirement, and expiry of old notifications from departed senders. [TCP assumptions](ASSUMPTIONS.md#tcp-deployment) ·
  [Reply freshness](ASSUMPTIONS.md#invariant-preservation-and-stabilization-replies) ·
  [Maintenance assumptions](ASSUMPTIONS.md#bounded-maintenance)

## Run the TCP driver

Run one command in each of four terminals for a local ring.

```powershell
cargo run --bin chord-node -- 0  0=127.0.0.1:7000 10=127.0.0.1:7001 20=127.0.0.1:7002 30=127.0.0.1:7003
cargo run --bin chord-node -- 10 0=127.0.0.1:7000 10=127.0.0.1:7001 20=127.0.0.1:7002 30=127.0.0.1:7003
cargo run --bin chord-node -- 20 0=127.0.0.1:7000 10=127.0.0.1:7001 20=127.0.0.1:7002 30=127.0.0.1:7003
cargo run --bin chord-node -- 30 0=127.0.0.1:7000 10=127.0.0.1:7001 20=127.0.0.1:7002 30=127.0.0.1:7003
```

Across machines, use each machine's reachable IP address and keep the same
member table on all four. The binary constructs a node with
`NetworkNode::bind(local_id, members)` and calls `node.run()`, which waits
10 ms between iterations. Embedders can call `node.step()` on their own
schedule and receive its I/O result and ghost step record. The `initialize`
and `event_loop` driver functions provide the I/O-only interface.
The node runs a fixed-membership ring on a trusted network with eventual
packet delivery. [TCP deployment assumptions](ASSUMPTIONS.md#tcp-deployment)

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
