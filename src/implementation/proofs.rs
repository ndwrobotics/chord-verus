//! Proofs relating the driver's host map and sent-packet history to their model views.

use super::{refinement::model_hosts, HostState, Packet};
use crate::{
    hosts,
    ring::{between, HostID},
};
use vstd::prelude::*;

verus! {

pub(super) proof fn model_hosts_insert(states: Map<u64, HostState>, id: HostID, host: HostState)
    ensures model_hosts(states.insert(id.value, host)) == model_hosts(states).insert(id, host.model()),
{
    broadcast use Set::lemma_map_by_contains;
    assert(model_hosts(states.insert(id.value, host)) =~= model_hosts(states).insert(id, host.model()));
}

pub(super) open spec fn model_history(history: Seq<Packet>) -> Set<hosts::Packet> {
    history.map_values(|packet: Packet| packet.model()).to_set()
}

pub(super) proof fn history_can_deliver(history: Seq<Packet>, index: int)
    requires 0 <= index < history.len(),
    ensures model_history(history).contains(history[index].model()),
{
    let projected = history.map_values(|packet: Packet| packet.model());
    assert(projected[index] == history[index].model());
    projected.to_set_ensures();
}

pub(super) proof fn model_history_push(history: Seq<Packet>, packet: Packet)
    ensures model_history(history.push(packet)) == model_history(history).insert(packet.model()),
{
    let projected = history.map_values(|p: Packet| p.model());
    assert(history.push(packet).map_values(|p: Packet| p.model()) =~= projected.push(packet.model()));
    projected.lemma_push_to_set_commute(packet.model());
}

pub(super) proof fn failure_refines_step(
    previous: hosts::HostState, next: hosts::HostState, states: Map<HostID, hosts::HostState>,
    first: HostID, second: HostID, third: HostID,
)
    requires
        next == (hosts::HostState { is_live: false, pending_request: None, ..previous }),
        next.successors() == seq![first, second, third],
        first != previous.id(),
        second != previous.id(),
        third != previous.id(),
        first != third,
        between(previous.id(), first, second),
        between(previous.id(), second, third),
        (states.contains_key(first) && states.index(first).is_live())
            || (states.contains_key(second) && states.index(second).is_live())
            || (states.contains_key(third) && states.index(third).is_live()),
    ensures next.step_with_action(&previous, states, hosts::HostAction::Fail, None),
{
    let successors = next.successors();
    let after = states.insert(next.id(), next);
    assert(first != second && second != third);
    assert(forall |i: int, j: int| 0 <= i < successors.len() && 0 <= j < successors.len() && i != j
        ==> #[trigger] successors[i] != #[trigger] successors[j]);
    assert(successors.no_duplicates());
    assert(successors.contains(first) && successors.contains(second) && successors.contains(third));
    assert(exists |id: HostID| #[trigger] successors.contains(id) && after.contains_key(id) && after.index(id).is_live());
    assert(previous.fail(after, next) == Some(next));
}

} // verus!
