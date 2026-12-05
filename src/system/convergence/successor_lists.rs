//! Convergence of successor-list tails once the ring's first successors are fixed.

use super::{at_most_k_until_live_succ, SpecExecution, SpecState};
use crate::{
    hosts::{HostAction, HostState, R},
    ring::HostID,
};
use vstd::prelude::*;

verus! {

impl SpecState {
    // Compare against the successor chain in the fixed ring, which is independent
    // of the lists being repaired.
    pub(super) open spec fn has_successor_prefix(self, ring: Self, member: HostID, length: nat) -> bool {
        let list = self.host_states.index(member).successors();
        forall |i: int| 0 <= i < length ==> {
            let entry = #[trigger] list[i];
            ring.is_member(entry) && ring.best_descendant(member, (i + 1) as nat) == Some(entry)
        }
    }

    pub(super) proof fn first_descendant_is_best_successor(self, member: HostID)
        ensures self.best_descendant(member, 1) == self.best_succ(member),
    {
        reveal_with_fuel(SpecState::best_descendant, 2);
    }

    pub(super) proof fn full_successor_prefixes_are_ideal(self, ring: Self)
        requires
            forall |member: HostID| #[trigger] self.is_member(member) == ring.is_member(member),
            forall |member: HostID| self.is_member(member)
                ==> #[trigger] self.has_correct_neighbors(member),
            forall |member: HostID| self.is_member(member)
                ==> #[trigger] self.has_successor_prefix(ring, member, R as nat),
            self.fixed_successor_lengths(),
        ensures self.is_ideal(),
    {
        broadcast use vstd::seq::group_seq_axioms;

        assert forall |member: HostID| self.is_member(member) implies ({
            let list = self.host_states.index(member).successors();
            list.len() == R
                && self.has_correct_neighbors(member)
                && (forall |entry: HostID| #[trigger] list.contains(entry) ==> self.is_member(entry))
                && list[1..] == self.host_states.index(list[0]).successors()[..R - 1]
        }) by {
            let list = self.host_states.index(member).successors();
            assert(self.has_successor_prefix(ring, member, R as nat));
            assert(self.has_correct_neighbors(member));
            assert forall |entry: HostID| #[trigger] list.contains(entry) implies self.is_member(entry) by {
                let i = choose |i: int| 0 <= i < list.len() && list[i] == entry;
                assert(ring.is_member(list[i]));
            };

            let successor = list[0];
            assert(ring.best_descendant(member, 1) == Some(successor));
            ring.first_descendant_is_best_successor(member);
            assert(ring.best_succ(member) == Some(successor));
            let next_list = self.host_states.index(successor).successors();
            assert(self.has_successor_prefix(ring, successor, R as nat));
            assert(list[1..] =~= next_list[..R - 1]) by {
                assert forall |i: int| 0 <= i < R - 1 implies list[i + 1] == next_list[i] by {
                    assert(ring.best_descendant(member, (i + 2) as nat) == Some(list[i + 1]));
                    assert(ring.best_descendant(successor, (i + 1) as nat) == Some(next_list[i]));
                    ring.descendant_after_first(member, successor, (i + 1) as nat);
                    assert(list[1..][i] == next_list[..R - 1][i]);
                };
            };
        };
    }
}

impl SpecExecution {
    pub(super) open spec fn live_successors_fixed_from(self, from: nat) -> bool {
        self.membership_stable_from(from) && self.neighbors_fixed_from(from)
            && at_most_k_until_live_succ(from, 0, self)
    }

    pub(super) open spec fn successor_prefixes_from(self, fixed_from: nat, from: nat, length: nat) -> bool {
        let ring = self.trace(fixed_from);
        forall |at: nat, member: HostID| from <= at && #[trigger] self.trace(at).is_member(member)
            ==> self.trace(at).has_successor_prefix(ring, member, length)
    }

    // Prepending the fixed head makes the copied prefix one entry longer.
    pub(super) proof fn copy_extends_successor_prefix(
        self, fixed_from: nat, before: SpecState, after: SpecState, member: HostID, length: nat,
    )
        requires
            at_most_k_until_live_succ(fixed_from, 0, self),
            self.trace(fixed_from).is_member(member), after.is_member(member),
            1 <= length <= R,
            ({
                let successor = self.trace(fixed_from).neighbors(member).0;
                let list = before.host_states.index(successor).successors();
                before.is_member(successor) && list.len() == R
                    && before.has_successor_prefix(self.trace(fixed_from), successor, (length - 1) as nat)
                    && after.host_states.index(member).successors() == seq![successor] + list.take((R - 1) as int)
            }),
        ensures after.has_successor_prefix(self.trace(fixed_from), member, length),
    {
        broadcast use vstd::seq::group_seq_axioms;

        self.live_first_is_best(fixed_from, member);
        let ring = self.trace(fixed_from);
        let successor = ring.neighbors(member).0;
        let list = after.host_states.index(member).successors();
        let copied = before.host_states.index(successor).successors();
        assert forall |i: int| 0 <= i < length implies
            ring.is_member(#[trigger] list[i])
                && ring.best_descendant(member, (i + 1) as nat) == Some(list[i]) by {
            if i == 0 {
                assert(list[0] == successor);
                ring.first_descendant_is_best_successor(member);
            } else {
                assert(list[i] == copied[i - 1]);
                assert(ring.best_descendant(successor, i as nat) == Some(copied[i - 1]));
                ring.descendant_after_first(member, successor, i as nat);
            }
        };
    }

    // The next stabilization start witnesses completion of the fresh request.
    proof fn refresh_extends_successor_prefix(
        self, fixed_from: nat, from: nat, member: HostID, length: nat,
    ) -> (refreshed: nat)
        requires
            self.is_valid(), self.stabilizes_infinitely_often(),
            self.live_successors_fixed_from(fixed_from),
            fixed_from <= from, self.trace(fixed_from).is_member(member), 1 < length <= R,
            self.successor_prefixes_from(fixed_from, from, (length - 1) as nat),
        ensures
            from <= refreshed,
            self.trace(refreshed).has_successor_prefix(self.trace(fixed_from), member, length),
    {
        self.same_membership_at(fixed_from, fixed_from, from);
        let start = self.stabilization_at_or_after(fixed_from, from, member);
        self.same_membership_at(fixed_from, fixed_from, start + 1);
        let next_start = self.stabilization_at_or_after(fixed_from, start + 1, member);
        self.stabilization_starts_request(member, next_start);
        self.completed_refresh_extends_prefix(fixed_from, from, start, next_start, member, length)
    }

    pub(super) proof fn completed_refresh_extends_prefix(
        self, fixed_from: nat, from: nat, start: nat, until: nat, member: HostID, length: nat,
    ) -> (refreshed: nat)
        requires
            self.is_valid(), self.live_successors_fixed_from(fixed_from),
            fixed_from <= from <= start < until, self.trace(fixed_from).is_member(member),
            self.starts_stabilization(member, start), 1 < length <= R,
            self.trace(until).host_states.index(member).pending_successor_request().is_none(),
            self.successor_prefixes_from(fixed_from, from, (length - 1) as nat),
        ensures
            from <= refreshed <= until,
            self.trace(refreshed).has_successor_prefix(self.trace(fixed_from), member, length),
    {
        let ring = self.trace(fixed_from);
        let successor = ring.neighbors(member).0;
        self.live_first_is_best(fixed_from, member);
        self.stabilization_starts_request(member, start);
        self.fixed_neighbors_at(fixed_from, start, member);
        let request_id = self.trace(start).host_states.index(member).request_counter();
        assert(start + 1 < until);
        let pending = |host: HostState| host.pending_successor_request() == Some((successor, request_id));
        let finish = self.pending_request_completion(member, pending, start + 1, until);
        let before = self.trace(finish);
        let after = self.trace(finish + 1);
        self.same_membership_at(fixed_from, fixed_from, finish);
        self.same_membership_at(fixed_from, fixed_from, finish + 1);
        assert(before.is_member(member) && after.is_member(member));
        assert(before.is_member(successor));
        let (action, sent) = self.request_completion_action(member, finish, pending);
        after.host_states.index(member).completed_successor_request_effect(
            &before.host_states.index(member), before.host_states, action, sent, successor, request_id,
        );
        assert(!(action is Timeout));

        // Even a reply that leaves the list unchanged copies a snapshot taken in this round.
        let reply = action.received_packet().unwrap();
        assert(reply.stabilization_reply().is_some());
        let reply_at = self.query_reply_origin(start, finish, member, successor, request_id, reply);
        let reply_state = self.trace(reply_at);
        assert(reply_state.is_member(successor));
        assert(reply_state.has_successor_prefix(ring, successor, (length - 1) as nat));
        self.copy_extends_successor_prefix(fixed_from, reply_state, after, member, length);
        finish + 1
    }

    pub(super) proof fn successor_prefix_survives(
        self, fixed_from: nat, round_start: nat, from: nat, until: nat, member: HostID, length: nat,
    )
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            self.live_successors_fixed_from(fixed_from),
            fixed_from <= round_start <= from <= until,
            self.trace(fixed_from).is_member(member), 1 < length <= R,
            self.successor_prefixes_from(fixed_from, round_start, (length - 1) as nat),
            self.trace(from).has_successor_prefix(self.trace(fixed_from), member, length),
        ensures self.trace(until).has_successor_prefix(self.trace(fixed_from), member, length),
        decreases until - from,
    {
        if from < until {
            let prev = (until - 1) as nat;
            self.successor_prefix_survives(fixed_from, round_start, from, prev, member, length);
            let before = self.trace(prev);
            let after = self.trace(until);
            let old = before.host_states.index(member).successors();
            let new = after.host_states.index(member).successors();
            if old != new {
                self.same_membership_at(fixed_from, fixed_from, prev);
                self.same_membership_at(fixed_from, fixed_from, until);
                self.invariant_holds_at(prev);
                assert(!self.is_join(prev));
                let source = after.changed_successor_list_source(before, member);

                self.live_first_is_best(fixed_from, member);
                self.fixed_neighbors_at(fixed_from, prev, member);
                self.fixed_neighbors_at(fixed_from, until, member);
                let successor = self.trace(fixed_from).neighbors(member).0;
                assert(before.is_member(old[0]));
                assert(source == Some(successor));
                self.copy_extends_successor_prefix(fixed_from, before, after, member, length);
            }
        }
    }

    // Wait until each of the finitely many members has refreshed once in this round.
    proof fn successor_list_round_finishes(
        self, fixed_from: nat, from: nat, length: nat, members: Set<HostID>,
    ) -> (finished: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(), self.stabilizes_infinitely_often(),
            self.live_successors_fixed_from(fixed_from),
            fixed_from <= from, 1 < length <= R,
            self.successor_prefixes_from(fixed_from, from, (length - 1) as nat),
            forall |member: HostID| #[trigger] members.contains(member) ==> self.trace(fixed_from).is_member(member),
        ensures
            from <= finished,
            forall |at: nat, member: HostID| finished <= at && members.contains(member)
                ==> #[trigger] self.trace(at).has_successor_prefix(self.trace(fixed_from), member, length),
        decreases members.len(),
    {
        broadcast use vstd::set::group_set_lemmas;

        if members.len() == 0 {
            from
        } else {
            vstd::set::lemma_set_choose_len(members);
            let member = members.choose();
            let refreshed = self.refresh_extends_successor_prefix(fixed_from, from, member, length);
            let others = members.remove(member);
            let others_finished = self.successor_list_round_finishes(fixed_from, from, length, others);
            let finished = if refreshed < others_finished { others_finished } else { refreshed };
            assert forall |at: nat, id: HostID| finished <= at && members.contains(id)
                implies #[trigger] self.trace(at).has_successor_prefix(self.trace(fixed_from), id, length) by {
                if id == member {
                    self.successor_prefix_survives(fixed_from, from, refreshed, at, id, length);
                } else {
                    assert(others.contains(id));
                }
            };
            finished
        }
    }

    proof fn eventually_correct_successor_prefixes(
        self, fixed_from: nat, length: nat,
    ) -> (finished: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(), self.stabilizes_infinitely_often(),
            self.live_successors_fixed_from(fixed_from), 1 <= length <= R,
        ensures fixed_from <= finished, self.successor_prefixes_from(fixed_from, finished, length),
        decreases length,
    {
        broadcast use vstd::set::lemma_set_filter;
        let ring = self.trace(fixed_from);
        if length == 1 {
            assert forall |at: nat, member: HostID| fixed_from <= at && #[trigger] self.trace(at).is_member(member)
                implies self.trace(at).has_successor_prefix(ring, member, length) by {
                self.same_membership_at(fixed_from, fixed_from, at);
                self.fixed_neighbors_at(fixed_from, at, member);
                self.live_first_is_best(fixed_from, member);
                ring.first_descendant_is_best_successor(member);
                assert(ring.best_descendant(member, 1) == Some(ring.neighbors(member).0));
            };
            fixed_from
        } else {
            let from = self.eventually_correct_successor_prefixes(fixed_from, (length - 1) as nat);
            let members = ring.host_states.dom().filter(|member: HostID| ring.is_member(member));
            let finished = self.successor_list_round_finishes(fixed_from, from, length, members);
            assert forall |at: nat, member: HostID| finished <= at && #[trigger] self.trace(at).is_member(member)
                implies self.trace(at).has_successor_prefix(ring, member, length) by {
                self.same_membership_at(fixed_from, fixed_from, at);
                assert(members.contains(member));
            };
            finished
        }
    }

    /// Third phase: successive stabilization rounds make all list entries correct.
    pub(super) proof fn eventually_correct_successor_lists(self, fixed_from: nat) -> (finished: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(), self.stabilizes_infinitely_often(),
            self.membership_stable_from(fixed_from), self.neighbors_fixed_from(fixed_from),
            at_most_k_until_live_succ(fixed_from, 0, self),
            forall |at: nat, member: HostID| fixed_from <= at && #[trigger] self.trace(at).is_member(member)
                ==> self.trace(at).has_correct_neighbors(member),
        ensures fixed_from <= finished, self.ideal_from(finished),
    {
        let ring = self.trace(fixed_from);
        let finished = self.eventually_correct_successor_prefixes(fixed_from, R as nat);
        assert forall |at: nat| finished <= at implies #[trigger] self.trace(at).is_ideal() by {
            self.same_membership_at(fixed_from, fixed_from, at);
            self.invariant_holds_at(at);
            self.trace(at).well_formed_hosts_have_fixed_successor_lengths();
            let state = self.trace(at);
            assert forall |member: HostID| state.is_member(member)
                implies #[trigger] state.has_correct_neighbors(member) by { };
            assert forall |member: HostID| state.is_member(member)
                implies #[trigger] state.has_successor_prefix(ring, member, R as nat) by { };
            state.full_successor_prefixes_are_ideal(ring);
        };
        finished
    }
}

}
