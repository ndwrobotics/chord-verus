# Project assumptions

This file records conditions that the Chord model and its proofs rely on, including guarantees an implementation must provide.

## Request IDs survive failure and rejoin

Each `RingPosition` keeps its `next_request_id` across failures and rejoins. `SpecState::init` and `HostState::init` require an empty `pending_request` and a zero `next_request_id` for bootstrap and first registration, respectively. Bootstrap has an empty network, so a host with a pending request could wait for a reply to a request it never sent. A host uses the current ID when sending a request and advances the counter. Failure and rejoin clear `pending_request` and preserve `next_request_id`. An implementation must make the advanced counter durable before sending the request and preserve it when the same position becomes active again.

Reply handlers match the sender and request ID against the pending request. Reusing an ID could let a delayed reply from before a failure match a new request to the same peer. The host model represents persistence through its state transitions, and `host_step_preserves_request_sequence` proves the counter never decreases across those transitions. `SpecState::next` applies each existing host's transition to its stored pre-state. [Host model](src/hosts.rs) · [Host proofs](src/hosts/proofs.rs) · [System transition](src/system.rs)

The executable host uses a `u64` counter. A step that sends a fresh query requires the counter to be strictly below `u64::MAX` so it can commit the increment without wrapping. `send_request` reports `CounterExhausted` without returning any new state or packet when the increment would overflow. Reply steps that echo an ID do not consume a fresh ID. [Executable host transitions](src/implementation/mod.rs)

## Timeouts detect dead peers

An outstanding query can time out only if its destination is absent or non-live in the pre-state host map. This encodes Zave's perfect failure detection assumption. It lets stabilization discard a failed successor and rectify replace a failed predecessor. `HostState::step` models a timeout as a local action on the current pending request, with any retry or notification sent in that step. The model abstracts away timer delivery and elapsed time. When the first successor is dropped, the old tail position plus one modulo `2^M` fills the final slot so the new tail edge cannot skip a principal. [Host model](src/hosts.rs) · [Ring positions](src/ring.rs) · [Zave, §§ II, III-D and VII-A](https://arxiv.org/pdf/1610.01140)

The caller supplies the host and request ID captured when scheduling a timer, and the in-memory driver supplies the pre-state host map. The host checks the ID and the peer's liveness before applying the timeout. Timer events for retired requests are ignored. [Driver events](src/implementation/driver.rs) · [Timeout handler](src/implementation/mod.rs)

## Packet delivery in the executable driver

The driver exposes delivery by index into its append-only history of packets emitted by host steps. Indices stay valid after delivery, so a caller can model packet delay, reordering, duplication, and loss by choosing which entries to deliver and when. The model view maps this history to a set of sent packets, and the driver proof uses index membership to satisfy `SpecState::next`'s delivery guard. [Driver](src/implementation/driver.rs) · [Driver refinement proofs](src/implementation/proofs.rs) · [System transition](src/system.rs)

## Failures covered by the host model

`HostState::fail` requires the failing host’s successor list to have `R` entries at distinct positions in clockwise order after the owner, excluding the owner's position, and at least one live entry in the updated host map. `SpecState::next` additionally admits the loss of a live member only if every surviving member still has a live successor-list entry and at least `R + 1` principal positions remain. These system-wide conditions encode the operating assumptions on failures. They preserve successor redundancy and the principal threshold used by the ring proofs. [Host model](src/hosts.rs) · [System transition](src/system.rs) · [Zave, §§ VII-A–B](https://arxiv.org/pdf/1610.01140#page=10)

## Join contact

A join reads a live contact's successor list from the pre-state. The contact's map key must match its stored ID, the list must have `R` entries, and the joining position must lie strictly clockwise between the contact and its first successor. The join copies that list and sets the predecessor to the contact. These guards encode the successful lookup and query in Zave's join step. [Host model](src/hosts.rs) · [Zave, § III-C](https://arxiv.org/pdf/1610.01140#page=5)

## State representation for Zave's invariant

Each ring position denotes one logical node. The host map is keyed by `RingPosition`, and packet endpoints, predecessor pointers, and successor entries use the same type. Registration requires an absent key, and a failed node retains its map entry for rejoin. `RingPosition::new` reduces raw values modulo `2^M`, so an implementation deriving positions from another identifier must resolve collisions before admitting distinct nodes. Bootstrap and registration check that the supplied host ID and successor and predecessor references are in range because Verus type invariants do not constrain spec values. The initial network is empty, and the modeled packet transitions copy positions from host state or earlier packets. Timeout padding also yields an in-range position through reduction modulo `2^M`. [Ring positions](src/ring.rs) · [Host model](src/hosts.rs) · [System transitions](src/system.rs)

Zave's model assumes each live member has exactly `R` successor entries. The fixed length is used to derive successor-list properties from the `R + 1` principal threshold. `SpecState::init` requires exactly `R + 1` host entries in a state satisfying `Invariant`, with each map key matching the stored host's ID and each successor list having length `R`. The principal count uses the set of principal map keys directly. [System initialization](src/system.rs) · [System invariant](src/system/invariant.rs) · [Zave, §§ II, III-A, and VI](https://arxiv.org/pdf/1610.01140)

`no_duplicates` checks both the length and the distinctness of ring positions in each extended successor list, including the owning member and any dead successor references. The shared `between` predicate uses Zave's circular ordering, so an arc with equal endpoints contains every other position. Principal membership, successor-list ordering, and the host transition guards use this same relation. `connected_appendages` follows the first live successor at each hop by looking up its position in the host map. [Ring ordering](src/ring.rs) · [Successor-list properties](src/system/invariant.rs) · [Best-successor graph](src/system.rs) · [Zave, §§ III-A and VI-B–C](https://arxiv.org/pdf/1610.01140)

## Non-join preservation and stabilization replies

The preservation proof tracks fixed successor-list lengths, valid live host and successor positions, and agreement between live hosts' IDs and map keys. It also tracks that a pending predecessor-stabilization query still targets a position strictly between the requesting host and its current first successor. Bootstrap establishes these conditions. The host-step proof establishes the pending-query condition when the query is created and preserves it until the request is cleared. This lets the predecessor reply proof use a subarc of the existing first edge. [Host proofs](src/hosts/proofs.rs) · [System preservation](src/system/preservation.rs)

The preservation theorem requires a stabilization reply that changes a successor list to supply the current list of a live sender. The sender provides a live entry, and the copied edges already skip no principal in the pre-state. This premise captures the atomic-query reasoning in Zave's proof. It is encoded in `next_non_join_with_current_replies`. The general `SpecState::next` still permits delayed snapshots, so preservation for that relation needs further proof or a protocol change. [System preservation](src/system/preservation.rs) · [Open obligation](TODO.md) · [Zave, §§ III-B and VII-A](https://arxiv.org/pdf/1610.01140)

## Execution traces for convergence

`SpecExecution::is_valid` requires a trace to start in `SpecState::init` and each pair of consecutive states to satisfy `SpecState::next`. `eventually_ideal` uses this premise so that adding or losing a live member between consecutive states represents a join or failure of the modeled protocol. Registration starts the host as non-live, and a failure of an already-dead host leaves membership unchanged. The validity premise permits infinite stuttering. A convergence proof still needs progress assumptions. [System execution](src/system.rs) · [Convergence predicate](src/system/convergence.rs)
