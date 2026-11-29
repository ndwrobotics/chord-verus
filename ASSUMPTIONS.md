# Project assumptions

This file records conditions that the Chord model and its proofs rely on, including guarantees an implementation must provide.

## Request IDs survive failure and rejoin

Each `HostID` keeps its `next_request_id` across failures and rejoins. `SpecState::init` and `HostState::init` require an empty `pending_request` and a zero `next_request_id` for bootstrap and first registration, respectively. Bootstrap has an empty network, so a host with a pending request could wait for a reply to a request it never sent. A host uses the current ID when sending a request and advances the counter. Failure and rejoin clear `pending_request` and preserve `next_request_id`. An implementation must make the advanced counter durable before the request can leave the host, so a crash cannot cause it to reuse an ID when it rejoins with the same `HostID`.

Reply handlers match the sender and request ID against the pending request. Reusing an ID could let a delayed reply from before a failure match a new request to the same peer. The host model represents persistence through its state transitions, and `host_step_preserves_request_sequence` proves the counter never decreases across those transitions. `SpecState::next` applies each existing host's transition to its stored pre-state. [Host model](src/hosts.rs) · [Host proofs](src/hosts/proofs.rs) · [System transition](src/system.rs)

## Failures covered by the host model

`HostState::fail` requires the failing host’s successor list to have `R` entries at distinct positions in clockwise order after the owner, excluding the owner's position, and at least one live entry in the updated host map. `SpecState::next` additionally admits the loss of a live member only if every surviving member still has a live successor-list entry and at least `R + 1` principal positions remain. These system-wide conditions encode the operating assumptions on failures. They preserve successor redundancy and the principal threshold used by the ring proofs. [Host model](src/hosts.rs) · [System transition](src/system.rs) · [Zave, §§ VII-A–B](https://arxiv.org/pdf/1610.01140#page=10)

## Join contact

A join reads a live contact's successor list from the pre-state. The contact's map key must match its stored ID, the list must have `R` entries, and the joining position must lie strictly clockwise between the contact and its first successor. The join copies that list and sets the predecessor to the contact. These guards encode the successful lookup and query in Zave's join step. [Host model](src/hosts.rs) · [Zave, § III-C](https://arxiv.org/pdf/1610.01140#page=5)

## State representation for Zave's invariant

Zave's model assumes each live member has exactly `R` successor entries and that each identifier position denotes a unique node. The fixed length is used to derive successor-list properties from the `R + 1` principal threshold. `SpecState::init` requires an empty network and exactly `R + 1` entries in a state satisfying `Invariant`. It also checks that each map key matches the stored host's ID and each successor list has length `R`. The system predicate counts principal ring positions once because distinct `HostID`s can share a position. Future proofs applying Zave's results need to maintain the fixed list length and establish the correspondence between host IDs and ring positions for modeled members and successor references. [System initialization](src/system.rs) · [System invariant](src/system/invariant.rs) · [Zave, §§ II, III-A, and VI](https://arxiv.org/pdf/1610.01140)

`no_duplicates` checks both the length and the distinctness of ring positions in each extended successor list, including the owning member and any dead successor references. The shared `between` predicate uses Zave's circular ordering, so an arc with equal endpoints contains every other position. Principal membership, successor-list ordering, and the host transition guards use this same relation. `connected_appendages` follows the first live successor at each hop using `HostID` membership in the host map. [Ring ordering](src/ring.rs) · [Successor-list properties](src/system/invariant.rs) · [Best-successor graph](src/system.rs) · [Zave, §§ III-A and VI-B–C](https://arxiv.org/pdf/1610.01140)

## Execution traces for convergence

`SpecExecution::is_valid` requires a trace to start in `SpecState::init` and each pair of consecutive states to satisfy `SpecState::next`. `eventually_ideal` uses this premise so that adding or losing a live member between consecutive states represents a join or failure of the modeled protocol. Registration starts the host as non-live, and a failure of an already-dead host leaves membership unchanged. The validity premise permits infinite stuttering. A convergence proof still needs progress assumptions. [System execution](src/system.rs) · [Convergence predicate](src/system/convergence.rs)
