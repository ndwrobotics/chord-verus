# Project assumptions

This file records conditions that the Chord model and its proofs rely on, including guarantees an implementation must provide.

## Request IDs survive failure and rejoin

Each `HostID` keeps its `next_request_id` across failures and rejoins. A host starts at zero on first initialization, uses the current ID when sending a request, and advances the counter. Failure and rejoin clear `pending_request` and preserve `next_request_id`. An implementation must make the advanced counter durable before the request can leave the host, so a crash cannot cause it to reuse an ID when it rejoins with the same `HostID`.

Reply handlers match the sender and request ID against the pending request. Reusing an ID could let a delayed reply from before a failure match a new request to the same peer. The host model represents persistence through its state transitions, and `host_step_preserves_request_sequence` proves the counter never decreases across those transitions. [Host model](src/hosts.rs) · [Host proofs](src/hosts/proofs.rs)

## Failures covered by the host model

`HostState::fail` is enabled only when the failing host’s successor list satisfies `valid_successors` against the host map supplied to that step. The list must contain `K` distinct entries in ring order as checked by `between`, with at least one listed host live in that map. Any result using `HostState::step` covers the failure transitions admitted by this guard. [Host model](src/hosts.rs)
