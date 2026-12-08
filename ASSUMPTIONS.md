# Project assumptions

This file records conditions that the Chord model and its proofs rely on, including guarantees an implementation must provide.

## Driver refinement contract

[`DriverExecution`](src/implementation/driver_contract.rs) projects recorded executable host maps with the host abstraction function and carries the send history and action labels into `SpecExecution`. A driver must derive these records from the run it executes. `refine_prefix` and `refine_execution` require the following conditions.

| Condition | What the in-memory driver establishes |
| --- | --- |
| **Initialization.** The projected initial state satisfies `SpecState::init`, including an empty sent set. | `LocalDriver::bootstrap` constructs the four-node ring with empty request state and history. `LocalDriver::new` accepts caller-supplied hosts, so a run using it needs its own proof of the initial-state condition. |
| **Atomic events.** Each edge changes only the acting host and follows its verified local transition, registers a fresh inactive host, or stutters. The join snapshot and timeout evidence come from the pre-state. | Each `LocalDriver::step` runs one event against the shared host map. The join reads a live contact's current successor list, and a request-specific timeout checks the peer is absent or non-live. The map retains failed hosts and their request counters and processed trigger records. |
| **Failures.** Removing a live member must leave every survivor with a live successor-list entry and preserve at least `R + 1` principals. The host's local failure guard also applies. | `failure_allowed` checks survivor redundancy and the principal threshold before committing a live failure. The local handler checks the failing host's list. |
| **Network.** The send history grows with the handler's actual send. Every handled or discarded packet identifies an earlier edge that sent the same packet. | Delivery indexes the append-only history. Ghost send indices identify send occurrences even when packets have equal values. A caller can delay, replay, reorder, or omit delivery. |

The in-memory driver appends a snapshot, action, and called host on each call and proves that every recorded edge meets the contract. `refine_trace` applies the finite-prefix theorem once the initial-state condition holds. An ignored event or counter exhaustion records a stutter and counts as a call on the host's clock. The trace and clocks are ghost state. [In-memory driver](src/implementation/local_driver.rs) · [LocalDriver proofs](src/implementation/local_driver/proofs.rs)

**Additional conditions for convergence.** The driver trace must satisfy the protocol's reply admission rule and supply a stable-membership suffix with bounded maintenance in an observation window that reaches the deadline. The in-memory driver enforces reply admission. Its caller schedules successful stabilization starts, packet dispatch, dead-request retirement, and expiry of old notifications. The checked `u64` request counter bounds executable progress. [Driver convergence theorem](src/implementation/driver_contract.rs) · [Protocol convergence](src/system/convergence.rs)

## TCP deployment

- **Fixed bootstrap membership.** Every process starts one member from the same table of four distinct in-range IDs and reachable TCP endpoints. `NetworkNode::bind` sorts the table clockwise and constructs the local successor list and predecessor. Members stay live throughout the run. Starting a process after the others is supported during initial deployment. Restarting a member mid-run would reset its request counter and handled triggers, so it requires a persistence mechanism. The TCP loop drives stabilization and rectification. Join, failure, and timeout transitions require additional membership and liveness evidence.
- **Packet origin and delivery.** The deployment supplies a trusted network where inbound Chord frames come from the configured peers and every sent packet eventually reaches its receiver. `NetworkNode` checks the frame and endpoint IDs. The send queue retries connection and write errors, and readers keep partial frames across iterations. A completed TCP write counts as a send attempt accepted by the transport. Eventual receipt depends on the deployment assumption. Transport errors never change ring membership.
- **Scheduling.** Each member initializes with `NetworkNode::bind` and then repeatedly calls `step`, directly or through `NetworkNode::run` or the driver wrapper. Each iteration calls at most one host handler. A successful iteration returns one ghost step record, using a stutter when no handler runs. The I/O result is separate, so an error after a transition still returns its record. The node alternates first choice between incoming TCP and maintenance, and within maintenance alternates between stabilization and deferred rectification when both are ready.
- **Socket boundary.** `SocketNode` trusts the TCP implementation, operating system, frame codec, clock, and validated address table. The socket contract supplies the ghost origin of each decoded frame as the sender and its local host-event index. That origin must identify the actual transmission, even when separate sends carry identical packets. The verified loop retains the origin on retries and when deferring incoming rectify triggers. Origin metadata is ghost state and is erased from executable code.
- **Implementation network.** `ImplementationState` pairs the node map with an initially empty `ImplementationNetwork`. A committed host emission adds the concrete packet and its global edge under the sender's local event index. Any dispatched receive must cite a matching concrete packet already in the pre-state network. This makes send-before-receive explicit and keeps equal packets from distinct emissions separate. The history models queueing as the logical send and handler dispatch as the receive. TCP writes, retries, and deferred frames occur inside that boundary. The history retains entries after dispatch, so it permits repeated dispatch and places no deadline on dispatch. Eventual delivery remains a deployment premise for progress.
- **Global execution order.** For independently running nodes, the deployment model supplies a single schedule of event-loop calls that preserves each node's order. It also supplies the actual initial nodes and the scheduled node's output and receipt from each call. `state_at` replays these observations using the host call contract and the network transition. An admitted edge updates the scheduled node and records any send. The proof projects the replay to the raw packet model and links each receive to its original global send edge. The TCP safety projection requires evidence that the replay meets the protocol's reply admission rule. Convergence additionally requires the timing premises of the generic theorem.

[Verified TCP loop](src/implementation/network_node.rs) · [Socket boundary](src/implementation/network_node/socket.rs) · [Implementation network](src/implementation/network_driver/network.rs) · [Driver and theorem](src/implementation/network_driver/network_driver.rs) · [Call correspondence and refinement proofs](src/implementation/network_driver/proofs.rs)

## Request and rectify trigger IDs survive failure and rejoin

Each `RingPosition` keeps its `next_request_id` across failures and rejoins. `SpecState::init` and `HostState::init` require an empty `pending_request`, a zero `next_request_id`, and an empty set of handled rectify triggers for bootstrap and first registration. Bootstrap has an empty network, so a host with a pending request could wait for a reply to a request it never sent. A host uses the current ID when sending a request or a `RectifyTrigger` and advances the shared counter. Failure and rejoin clear `pending_request` and preserve the counter and the handled-trigger set. An implementation must make the advanced counter durable before sending and preserve it when the same position becomes active again.

Reply handlers match the sender and request ID against the pending request. Reusing an ID could let a delayed reply from before a failure match a new request to the same peer. The host model represents persistence through its state transitions, and `host_step_preserves_request_sequence` proves the counter never decreases across those transitions. `SpecState::next` applies each existing host's transition to its stored pre-state. [Host model](src/hosts.rs) · [Host proofs](src/hosts/proofs.rs) · [System transition](src/system.rs)

The in-memory driver retains the host's counter and the full set of handled `(sender, trigger_id)` pairs across failure and rejoin. Recording the full set lets a delayed first delivery remain eligible after a higher ID has been handled. If advancing the checked executable `u64` counter fails, the event records a stutter and commits neither a host update nor a packet send. The executable refinement is for finite traces. An infinite model execution with recurring successful stabilization uses unbounded counters. [Executable host](src/implementation/mod.rs) · [LocalDriver](src/implementation/local_driver.rs)

## Timeouts detect dead peers

An outstanding query can time out only if its destination is absent or non-live in the pre-state host map. This encodes Zave's perfect failure detection assumption. It lets stabilization discard a failed successor and rectify replace a failed predecessor. `HostState::step` models a timeout as a local action on the current pending request, with any retry or notification sent in that step. The model abstracts away timer delivery and elapsed time. When the first successor is dropped, the old tail position plus one modulo `2^M` fills the final slot so the new tail edge cannot skip a principal. [Host model](src/hosts.rs) · [Ring positions](src/ring.rs) · [Zave, §§ II, III-D and VII-A](https://arxiv.org/pdf/1610.01140)

The caller supplies the host and request ID captured when scheduling a timer, and the in-memory driver supplies the pre-state host map. The host checks the ID and the peer's liveness before applying the timeout. Timer events for retired requests are ignored. [Driver events](src/implementation/local_driver.rs) · [Timeout handler](src/implementation/mod.rs)

## Packet delivery in the executable driver

The driver exposes delivery by index into its append-only history of packets emitted by host steps. Indices stay valid after delivery, so a caller can model packet delay, reordering, duplication, and loss by choosing which entries to deliver and when. The model view maps this history to a set of sent packets. Ghost state associates each history index with its original send edge. Handling or discarding a packet cites that edge and checks `SpecState::next_with_action`. An ignored event records `SystemAction::Stutter`. A matching stabilization reply can carry an obsolete snapshot. The driver records a discard when the reply would change the successor list and the sender is dead or its list differs. The original query stays pending. A caller can deliver the request again by its original history index, then immediately deliver the fresh reply from a live sender. For a dead sender, the request-specific timeout can retire it. [LocalDriver](src/implementation/local_driver.rs) · [LocalDriver proofs](src/implementation/local_driver/proofs.rs) · [System transition](src/system.rs)

## Failures covered by the host model

`HostState::fail` requires the failing host’s successor list to have `R` entries at distinct positions in clockwise order after the owner, excluding the owner's position, and at least one live entry in the updated host map. `SpecState::next` additionally admits the loss of a live member only if every surviving member still has a live successor-list entry and at least `R + 1` principal positions remain. These system-wide conditions encode the operating assumptions on failures. They preserve successor redundancy and the principal threshold used by the ring proofs. [Host model](src/hosts.rs) · [System transition](src/system.rs) · [Zave, §§ VII-A–B](https://arxiv.org/pdf/1610.01140#page=10)

## Join contact

A join reads a live contact's successor list from the pre-state. The contact's map key must match its stored ID, the list must have `R` entries, and the joining position must lie strictly clockwise between the contact and its first successor. The join copies that list and sets the predecessor to the contact. These guards encode the successful lookup and query in Zave's join step. [Host model](src/hosts.rs) · [Zave, § III-C](https://arxiv.org/pdf/1610.01140#page=5)

## State representation for Zave's invariant

Each ring position denotes one logical node. The host map is keyed by `RingPosition`, and packet endpoints, predecessor pointers, and successor entries use the same type. Registration requires an absent key, and a failed node retains its map entry for rejoin. `RingPosition::new` reduces raw values modulo `2^M`, so an implementation deriving positions from another identifier must resolve collisions before admitting distinct nodes. Bootstrap and registration check that the supplied host ID and successor and predecessor references are in range because Verus type invariants do not constrain spec values. Trace induction establishes `host_ids_well_formed` for every registered position, including positions of failed nodes that may rejoin. The initial network is empty, and the modeled packet transitions copy positions from host state or earlier packets. Timeout padding also yields an in-range position through reduction modulo `2^M`. [Ring positions](src/ring.rs) · [Host model](src/hosts.rs) · [System transitions](src/system.rs)

Zave's model assumes each live member has exactly `R` successor entries. The fixed length is used to derive successor-list properties from the `R + 1` principal threshold. `SpecState::init` requires exactly `R + 1` host entries in a state satisfying `Invariant`, with each map key matching the stored host's ID and each successor list having length `R`. The principal count uses the set of principal map keys directly. [System initialization](src/system.rs) · [System invariant](src/system/invariant.rs) · [Zave, §§ II, III-A, and VI](https://arxiv.org/pdf/1610.01140)

`no_duplicates` checks both the length and the distinctness of ring positions in each extended successor list, including the owning member and any dead successor references. The shared `between` predicate uses Zave's circular ordering, so an arc with equal endpoints contains every other position. Principal membership, successor-list ordering, and the host transition guards use this same relation. `connected_appendages` follows the first live successor at each hop by looking up its position in the host map. [Ring ordering](src/ring.rs) · [Successor-list properties](src/system/invariant.rs) · [Best-successor graph](src/system.rs) · [Zave, §§ III-A and VI-B–C](https://arxiv.org/pdf/1610.01140)

## Invariant preservation and stabilization replies

The preservation proof tracks fixed successor-list lengths, valid live host and successor positions, and agreement between live hosts' IDs and map keys. It also tracks that a pending predecessor-stabilization query still targets a position strictly between the requesting host and its current first successor. Bootstrap establishes these conditions. The host-step proof establishes the pending-query condition when the query is created and preserves it until the request is cleared. This lets the predecessor reply proof use a subarc of the existing first edge. [Host proofs](src/hosts/proofs.rs) · [System preservation](src/system/preservation.rs)

A stabilization reply that changes a successor list must supply the current list of a live sender. The sender provides a live entry, and the copied edges already skip no principal in the pre-state. `SpecExecution::is_valid` enforces this admission rule, which captures Zave's atomic-query reasoning. The raw packet relation describes handler behavior and send provenance for refinement. [System preservation](src/system/preservation.rs) · [Zave, §§ III-B and VII-A](https://arxiv.org/pdf/1610.01140)

`LocalDriver::refine_with_invariant` proves admission and the invariant with its six corollaries for each recorded snapshot from bootstrap. `NetworkDriver::refine_with_invariant` requires `list_changing_replies_are_current` on the TCP trace to establish the same guarantee. [LocalDriver theorem](src/implementation/local_driver/proofs.rs) · [TCP driver theorem](src/implementation/network_driver/network_driver.rs)

## Execution traces for convergence

`SpecExecution::is_valid` requires the trace to start in `SpecState::init` and each consecutive state pair to satisfy its recorded `SystemAction` and the reply admission rule. Each handled or discarded packet cites an earlier edge that sent the same packet. The edge identifies the send occurrence even when separate sends produce identical packet values. The model permits dispatching a send more than once, as in the packet-history model. A live recipient may discard an unmatched reply, an obsolete stabilization snapshot, or a previously handled rectify trigger. Discards stutter in the state projection and retain the exact dispatch label and send occurrence. [System execution](src/system.rs) · [Projection proof](src/system/proofs.rs) · [Host actions](src/hosts.rs)

`protocol_convergence` requires a valid execution with bounded maintenance and a suffix in which no joins or failures change membership. `SpecExecution::membership_stable_from` checks for those changes between consecutive states. Registration starts the host as non-live, and a failure of an already-dead host leaves membership unchanged. Stable membership supplies a fixed set of members for the convergence argument. `SpecExecution::eventually_ideal` states the goal that every state from some point onward is ideal. [Convergence specification](src/system/convergence.rs)

`SpecState::init` establishes Zave's invariant and live-host well-formedness. The join proof transfers a live successor witness and shows that the joining list preserves all existing principals. Each other admitted step preserves the same facts, which `invariant_holds_at` carries to every state. [Trace preservation](src/system/preservation.rs)

### After membership losses stop

Valid initialization and registration restrict each member to one of the
`2^63` positions. Once membership losses cease, each later join strictly
increases the live set. The finite-set argument establishes an eventual
stable suffix even if some joins happen after the last loss. A final join
may occur arbitrarily late, so the maintenance deadline starts at the
stable suffix. The corollary requires a valid protocol execution
and bounded maintenance at every possible stable anchor.
[Finite membership proof](src/system/convergence/membership.rs)

## Bounded maintenance

`MaintenanceWindow` supplies a stable-membership start state, an observation end state, and a positive budget `G` in global edges. [Maintenance predicates](src/system/convergence/progress.rs)

- Every live host starts stabilization successfully in each full window of `G` edges. Attempts while a request is pending, scheduling other work, or exhausting a counter can prevent a successful start. Dispatch of an obsolete stabilization reply counts toward packet service and leaves the query pending. For a still-live peer, the schedule must deliver a usable reply in time for the next successful start. Re-dispatching the original request and immediately applying the resulting reply is one way to do this.
- Each send during stable membership between live endpoints is handled or discarded within `G` edges of the post-send state. Dispatch is tied to the individual send edge. A duplicate notification discard witnesses earlier handling of that same occurrence.
- Each pending request to a dead peer retires within `G` edges. A fresh query to a dead peer needs a timeout. A timeout remains available when an obsolete reply from a now-dead peer is discarded.
- A notification sent before membership stabilized by a sender now absent from the live set cannot start rectification after the first `G` edges of the stable suffix. The protocol retains sends and the driver allows replay, so this requires an expiry or scheduling policy for first deliveries. Duplicates may still be discarded. Another `G` edges suffice for recipients to retire pending queries from these notifications because a new stabilization requires an idle host. [Rectification proof](src/system/convergence/rectification.rs)

For `N` live nodes and `R` successor entries, the deadline is `(4(R - 1) + 4(2N² + 1)) × G` global edges after membership stabilizes. Repairing the first successor and repairing the successor-list tails each take at most `2(R - 1) × G` edges. Once first successors and rectification candidates are live, each host has at most `2N` live positions that can improve its two pointers. A window of `4G` edges either spends some of this total rank or establishes reciprocity. Correct pointers have zero rank and stay fixed. The reply admission rule preserves the repaired list prefixes. [Convergence proof](src/system/convergence.rs) · [Neighbor proofs](src/system/convergence/neighbors.rs) · [Successor-list convergence](src/system/convergence/successor_lists.rs)

## LocalDriver clocks and liveness

`LocalTiming` specifies a positive bound `H` in calls to the relevant host and a positive scheduling skew `S`. The speed assumption is a sliding-window guarantee. From the start of stable membership onward, each live host gets at least one call in every completed block of `N × S` driver calls. A round-robin schedule over the live hosts has `S = 1`. Idle calls, calls to inactive hosts, and errors consume slots in this bound. Long-run relative rates alone allow arbitrarily long pauses. The clock proof counts calls to each host and derives `G = N × S × H` global edges. [LocalDriver clock proof](src/implementation/local_driver/progress.rs)

The caller must bound successful starts, packet dispatch, and retirement of requests to dead peers using those host clocks. Packet timing starts at the post-send state and uses the recipient's clock, so it covers both transport availability and service. Old notifications from departed senders must stop entering rectification once the recipient has taken `H` calls since the start of stable membership. Indexed delivery and the verified handlers permit schedules that violate these policies. [LocalDriver timing premises](src/implementation/local_driver/progress.rs) · [Scheduler and packet history](src/implementation/local_driver.rs)

`LocalDriver::stabilize_within_deadline` applies to a recorded execution that extends through the deadline and meets the timing premises. Every recorded snapshot from the returned stabilization point through the final snapshot is ideal. The proof extends the final snapshot with ghost stutters to reuse the protocol theorem. Those stutters supply neither host calls nor maintenance events, and the timing premises only use windows within the observed trace. A concrete scheduler or deployment must establish the premises for its own execution. [LocalDriver liveness theorem](src/implementation/local_driver/progress.rs) · [Trace projection](src/implementation/local_driver/proofs.rs)

## Synchronous delivery in protocol edges

`SynchronousBounds` measures delivery delay `D` and the period `P` between
successful stabilization starts in logical edges. Both bounds are positive,
and even a stutter consumes one edge. In each full service window, a peer
that stays live starts stabilization, and each send whose endpoints remain
live through its deadline is dispatched within `D` edges. A later successful
start witnesses retirement of any older pending request. Each handled packet
must also be at most `D` edges old, including a replay and a packet sent by a
peer that has since departed. This age bound prevents old notifications from
starting rectification after the first maintenance window. A discard can
witness dispatch of its send occurrence without starting rectification.

The convergence deadline uses `G = max(D, P)` and starts once membership is
stable. The after-last-loss theorem requires these service bounds on every
finite prefix, so it also covers joins that occur after the last failure.
`LocalDriver::synchronous_stabilize_within_deadline` applies the same theorem
to a recording that reaches the deadline. The caller supplies service evidence
through that deadline and the age bound across all observed edges. Ghost
stutters after the recording supply no service events. These are assumptions
on the scheduler and transport, measured in logical steps.
[Protocol timing proof](src/system/convergence/synchronous.rs) ·
[LocalDriver timing proof](src/implementation/local_driver/synchronous.rs)

## Ideal-snapshot routing

A key is a `HostID` position. Its owner is the first live member encountered
clockwise starting at the key, including the key itself when it is a member.
Lookup starts at a live member in an ideal snapshot. Correct first successors
let each hop either identify the owner or move strictly closer to the key.

`LocalDriver::snapshot_router` requires an ideal snapshot with registered
keys in the identifier space. Bootstrap establishes both conditions. Finger
`i` points to the owner of the member's position plus
`2^i` modulo `2^63`. The router borrows the driver for its lifetime, so
ordinary Rust borrowing prevents any maintenance or membership change while
that cache is in use. After maintenance, callers can build a new cache when the
snapshot is ideal again. The checked hop bound uses the number of registered
positions and assumes no distribution of IDs.
[Snapshot routing](src/implementation/local_driver/routing.rs)
