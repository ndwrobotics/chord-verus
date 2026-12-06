//! Proofs relating the driver's host map and sent-packet history to their model views.

use super::{refinement::{local_failure, model_hosts}, HostState, Packet};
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

proof fn adjacent_successors_are_ordered(
    host: hosts::HostState, states: Map<HostID, hosts::HostState>, i: int,
)
    requires host.valid_successors(states), 0 <= i && i + 1 < host.successors().len(),
    ensures
        host.id() != host.successors()[i + 1],
        between(host.id(), host.successors()[i], host.successors()[i + 1]),
{
}

/// The three executable successor checks decide the host-local failure guard.
pub(super) proof fn local_failure_matches_checks(
    previous: hosts::HostState, states: Map<HostID, hosts::HostState>,
    first: HostID, second: HostID, third: HostID,
)
    requires previous.successors() == seq![first, second, third],
    ensures local_failure(previous, states).is_some() == ({
        let owner = previous.id();
        first != owner && second != owner && third != owner && first != third
            && between(owner, first, second) && between(owner, second, third)
            && ((states.contains_key(first) && states.index(first).is_live())
                || (states.contains_key(second) && states.index(second).is_live())
                || (states.contains_key(third) && states.index(third).is_live()))
    }),
{
    broadcast use vstd::map::group_map_lemmas;
    broadcast use vstd::seq::group_seq_axioms;

    let owner = previous.id();
    let next = hosts::HostState { is_live: false, pending_request: None, ..previous };
    let after = states.insert(owner, next);
    let successors = next.successors();

    assert forall |id: HostID| #[trigger] successors.contains(id)
        == (id == first || id == second || id == third) by {
        if successors.contains(id) {
            let index = successors.lemma_contains_to_index(id);
            assert(index == 0 || index == 1 || index == 2);
        }
    };
    if next.valid_successors(after) {
        adjacent_successors_are_ordered(next, after, 0);
        adjacent_successors_are_ordered(next, after, 1);
        assert(successors[0] != successors[2]);
        let live = choose |id: HostID| #[trigger] successors.contains(id)
            && after.contains_key(id) && after.index(id).is_live();
        assert(live != owner);
    }
    if first != owner && second != owner && third != owner && first != third
        && between(owner, first, second) && between(owner, second, third)
        && ((states.contains_key(first) && states.index(first).is_live())
            || (states.contains_key(second) && states.index(second).is_live())
            || (states.contains_key(third) && states.index(third).is_live()))
    {
        assert(first != second && second != third);
        assert(forall |i: int, j: int| 0 <= i < successors.len() && 0 <= j < successors.len() && i != j
            ==> #[trigger] successors[i] != #[trigger] successors[j]);
        assert(successors.no_duplicates());
        let live = if states.contains_key(first) && states.index(first).is_live() {
            first
        } else if states.contains_key(second) && states.index(second).is_live() {
            second
        } else {
            third
        };
        assert(successors.contains(live) && after.contains_key(live) && after.index(live).is_live());
        assert(forall |i: int, j: int| 0 <= i && j == i + 1 && j < successors.len()
            ==> owner != successors[j] && #[trigger] between(owner, successors[i], successors[j]));
        assert(next.valid_successors(after));
    }
}

} // verus!
