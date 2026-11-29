# Project assumptions

This file records conditions that the Chord model and its proofs rely on, including guarantees an implementation must provide.

## Request IDs survive failure and rejoin

Each `HostID` keeps its `next_request_id` across failures and rejoins. A host starts at zero on first initialization, uses the current ID when sending a request, and advances the counter. Failure and rejoin clear `pending_request` and preserve `next_request_id`. An implementation must make the advanced counter durable before the request can leave the host, so a crash cannot cause it to reuse an ID when it rejoins with the same `HostID`.

Reply handlers match the sender and request ID against the pending request. Reusing an ID could let a delayed reply from before a failure match a new request to the same peer. The host model represents persistence through its state transitions, and `host_step_preserves_request_sequence` proves the counter never decreases across those transitions. `SpecState::next` applies each existing host's transition to its stored pre-state. [Host model](src/hosts.rs) · [Host proofs](src/hosts/proofs.rs) · [System transition](src/system.rs)

## Failures covered by the host model

`HostState::fail` is enabled only when the failing host’s successor list satisfies `valid_successors` against the host map after updating the failing host. The list must contain `R` distinct entries in ring order as checked by `between`, with at least one listed host live in that map. Any result using `HostState::step` covers the failure transitions admitted by this guard. [Host model](src/hosts.rs)

## Join contact

A join reads a live contact's successor list from the pre-state. The contact's map key must match its stored ID, the list must have `R` entries, and the joining position must lie strictly clockwise between the contact and its first successor. The join copies that list and sets the predecessor to the contact. These guards encode the successful lookup and query in Zave's join step. [Host model](src/hosts.rs) · [Zave, § III-C](https://arxiv.org/pdf/1610.01140#page=5)

## State representation for Zave's invariant

Zave's model assumes each live member has exactly `R` successor entries and that each identifier position denotes a unique node. The fixed length is used to derive successor-list properties from the `R + 1` principal threshold. The system predicate uses each live map entry's key as the member's identity, so the key must match the stored host's ID. It checks the stored successor lists and counts principal ring positions once because distinct `HostID`s can share a position. Future proofs applying Zave's results need to establish the fixed list length and the correspondence between host IDs and ring positions for the modeled members and successor references. [System invariant](src/system/invariant.rs) · [Zave, §§ II, III-A, and VI](https://arxiv.org/pdf/1610.01140)

`no_duplicates` checks both the length and the distinctness of ring positions in each extended successor list, including the owning member and any dead successor references. `ordered_successor_lists` uses Zave's full-turn interpretation of equal endpoints. `connected_appendages` follows the first live successor at each hop using `HostID` membership in the host map. [Successor-list properties](src/system/invariant.rs) · [Best-successor graph](src/system.rs) · [Zave, §§ VI-B–C](https://arxiv.org/pdf/1610.01140#page=8)

## Execution traces for convergence

`SpecExecution::is_valid` requires a trace to start in `SpecState::init` and each pair of consecutive states to satisfy `SpecState::next`. `eventually_ideal` uses this premise so that adding or losing a live member between consecutive states represents a join or failure of the modeled protocol. Registration starts the host as non-live, and a failure of an already-dead host leaves membership unchanged. The validity premise permits infinite stuttering. A convergence proof still needs progress assumptions. [System execution](src/system.rs) · [Convergence predicate](src/system/convergence.rs)
