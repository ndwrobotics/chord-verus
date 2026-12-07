//! Proofs for executable host transitions.

use super::refinement::local_failure;
use crate::{
    hosts,
    ring::{between, HostID},
};
use vstd::prelude::*;

verus! {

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
    let next = hosts::HostState {
        is_live: false, pending_request: None, lookup: hosts::LookupStatus::Idle, ..previous
    };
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
