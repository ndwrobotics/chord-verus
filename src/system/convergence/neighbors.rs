//! Convergence of first successors and predecessors after membership stabilizes.

use super::{at_most_k_until_live_succ, MaintenanceWindow, SpecExecution, SpecState, SystemAction};
use crate::{
    hosts::{HostAction, HostState, Message, Packet},
    ring::{between, clockwise_order, clockwise_rank, HostID},
};
use vstd::prelude::*;

verus! {

// `clockwise_rank` uses the full u64 identifier range.
spec fn full_turn() -> int { 0x1_0000_0000_0000_0000 }

impl SpecState {
    pub(super) open spec fn neighbors(self, member: HostID) -> (HostID, HostID) {
        let host = self.host_states.index(member);
        (host.successors()[0], host.predecessor())
    }

    spec fn successor_distance(member: HostID, candidate: HostID) -> int {
        if candidate == member { full_turn() } else { clockwise_rank(member, candidate) }
    }

    spec fn predecessor_distance(self, member: HostID, candidate: HostID) -> int {
        if !self.is_member(candidate) {
            full_turn() + 1
        } else if candidate == member {
            full_turn()
        } else {
            full_turn() - clockwise_rank(member, candidate)
        }
    }

    spec fn closer_successors(self, member: HostID) -> Set<HostID> {
        self.live_members().filter(|id: HostID|
            Self::successor_distance(member, id) < Self::successor_distance(member, self.neighbors(member).0))
    }

    spec fn closer_predecessors(self, member: HostID) -> Set<HostID> {
        self.live_members().filter(|id: HostID| self.predecessor_distance(member, id)
            < self.predecessor_distance(member, self.neighbors(member).1))
    }

    spec fn neighbor_error(self, member: HostID) -> nat {
        self.closer_successors(member).len() + self.closer_predecessors(member).len()
    }

    proof fn neighbor_error_comparison(self, before: Self, member: HostID)
        requires
            self.live_members() == before.live_members(),
            forall |id: HostID| #[trigger] self.is_member(id) == before.is_member(id),
            ({
                let (old_successor, old_predecessor) = before.neighbors(member);
                let (successor, predecessor) = self.neighbors(member);
                (successor != old_successor ==> self.is_member(successor)
                    && between(member, successor, old_successor))
                    && (predecessor != old_predecessor ==> self.is_member(predecessor)
                        && (!before.is_member(old_predecessor) || between(old_predecessor, predecessor, member)))
            }),
        ensures
            self.neighbor_error(member) <= before.neighbor_error(member),
            self.neighbors(member) != before.neighbors(member)
                ==> self.neighbor_error(member) < before.neighbor_error(member),
    {
        broadcast use vstd::set::group_set_lemmas;
        let (old_successor, old_predecessor) = before.neighbors(member);
        let (successor, predecessor) = self.neighbors(member);
        if successor != old_successor {
            clockwise_order(member, member, successor, old_successor);
            assert(Self::successor_distance(member, successor) < Self::successor_distance(member, old_successor));
        }
        if predecessor != old_predecessor && before.is_member(old_predecessor) {
            clockwise_order(member, old_predecessor, predecessor, member);
        }
        broadcast use vstd::set::lemma_set_filter;
        assert(self.is_member(old_predecessor) == before.is_member(old_predecessor));
        assert(self.predecessor_distance(member, predecessor) <= before.predecessor_distance(member, old_predecessor));
        assert(self.closer_successors(member).subset_of(before.closer_successors(member)));
        assert(self.closer_predecessors(member).subset_of(before.closer_predecessors(member)));
        vstd::set_lib::lemma_len_subset(self.closer_successors(member), before.closer_successors(member));
        vstd::set_lib::lemma_len_subset(self.closer_predecessors(member), before.closer_predecessors(member));
        if successor != old_successor {
            assert(before.closer_successors(member).contains(successor));
            assert(!self.closer_successors(member).contains(successor));
            assert(self.closer_successors(member).subset_of(before.closer_successors(member).remove(successor)));
            vstd::set_lib::lemma_len_subset(
                self.closer_successors(member), before.closer_successors(member).remove(successor),
            );
        }
        if predecessor != old_predecessor {
            assert(before.is_member(predecessor));
            assert(self.predecessor_distance(member, predecessor) < before.predecessor_distance(member, old_predecessor));
            assert(before.closer_predecessors(member).contains(predecessor));
            assert(!self.closer_predecessors(member).contains(predecessor));
            assert(self.closer_predecessors(member).subset_of(before.closer_predecessors(member).remove(predecessor)));
            vstd::set_lib::lemma_len_subset(
                self.closer_predecessors(member), before.closer_predecessors(member).remove(predecessor),
            );
        }
    }

    proof fn correct_neighbors_have_zero_error(self, member: HostID)
        requires self.has_correct_neighbors(member),
        ensures self.neighbor_error(member) == 0,
    {
        broadcast use vstd::set::group_set_lemmas;
        let (successor, predecessor) = self.neighbors(member);
        assert forall |id: HostID| #[trigger] self.closer_successors(member).contains(id) implies false by {
            clockwise_order(member, member, id, successor);
        };
        assert forall |id: HostID| #[trigger] self.closer_predecessors(member).contains(id) implies false by {
            clockwise_order(member, predecessor, id, member);
        };
        assert(self.closer_successors(member) =~= Set::empty());
        assert(self.closer_predecessors(member) =~= Set::empty());
    }

    spec fn total_neighbor_error(self, members: Set<HostID>) -> nat
        decreases members.len(),
    {
        if members.len() == 0 {
            0
        } else {
            let member = members.choose();
            self.neighbor_error(member) + self.total_neighbor_error(members.remove(member))
        }
    }

    proof fn total_neighbor_error_bound(self, members: Set<HostID>)
        ensures self.total_neighbor_error(members) <= 2 * self.live_members().len() * members.len(),
        decreases members.len(),
    {
        broadcast use vstd::set::group_set_lemmas;
        if members.len() > 0 {
            let member = members.choose();
            let others = members.remove(member);
            self.total_neighbor_error_bound(others);
            self.live_members().lemma_len_filter(|id: HostID|
                Self::successor_distance(member, id) < Self::successor_distance(member, self.neighbors(member).0));
            self.live_members().lemma_len_filter(|id: HostID| self.predecessor_distance(member, id)
                < self.predecessor_distance(member, self.neighbors(member).1));
            assert(2 * self.live_members().len() * members.len()
                == 2 * self.live_members().len() * others.len() + 2 * self.live_members().len())
                by (nonlinear_arith) requires others.len() + 1 == members.len();
        }
    }

    proof fn total_neighbor_error_comparison(self, before: Self, members: Set<HostID>)
        requires forall |member: HostID| #[trigger] members.contains(member)
            ==> self.neighbor_error(member) <= before.neighbor_error(member),
        ensures
            self.total_neighbor_error(members) <= before.total_neighbor_error(members),
            (exists |member: HostID| #[trigger] members.contains(member)
                && self.neighbor_error(member) < before.neighbor_error(member))
                ==> self.total_neighbor_error(members) < before.total_neighbor_error(members),
        decreases members.len(),
    {
        broadcast use vstd::set::group_set_lemmas;
        if members.len() > 0 {
            let member = members.choose();
            let others = members.remove(member);
            self.total_neighbor_error_comparison(before, others);
            if exists |id: HostID| #[trigger] members.contains(id)
                && self.neighbor_error(id) < before.neighbor_error(id)
            {
                let id = choose |id: HostID| #[trigger] members.contains(id)
                    && self.neighbor_error(id) < before.neighbor_error(id);
                if id != member {
                    assert(others.contains(id));
                }
            }
        }
    }
}

impl SpecExecution {
    pub(super) proof fn live_first_is_best(self, at: nat, member: HostID)
        requires at_most_k_until_live_succ(at, 0, self), self.trace(at).is_member(member),
        ensures
            self.trace(at).is_best_succ(member, 0),
            self.trace(at).best_succ(member) == Some(self.trace(at).neighbors(member).0),
            self.trace(at).is_member(self.trace(at).neighbors(member).0),
    {
        let state = self.trace(at);
        let index = choose |i: int| #[trigger] state.is_best_succ(member, i) && i <= 0;
        assert(index == 0);
        reveal(SpecState::best_succ);
        let best = choose |i: int| state.is_best_succ(member, i);
        assert(best == 0);
    }

    proof fn first_successor_stays_live(self, stable_from: nat, from: nat, at: nat, member: HostID)
        requires
            self.neighbor_repair_from(stable_from, from), from <= at, self.trace(from).is_member(member),
        ensures
            self.trace(at).is_member(self.trace(at).neighbors(member).0),
            self.trace(at).host_states.index(member).successors().len() > 0,
    {
        self.live_first_is_best(from, member);
        let index = self.best_successor_index_at_most(stable_from, from, at, member, 0);
        assert(index == 0);
    }

    pub(super) open spec fn live_rectify_installations_from(self, from: nat) -> bool {
        forall |at: nat| from <= at && #[trigger] self.rectify_installation_at(at).is_some()
            ==> self.trace(at + 1).is_member(self.rectify_installation_at(at).unwrap())
    }

    pub(super) open spec fn neighbor_repair_from(self, stable_from: nat, from: nat) -> bool {
        self.is_valid() && self.membership_stable_from(stable_from)
            && self.invariant_preservation_assumptions() && stable_from <= from
            && at_most_k_until_live_succ(from, 0, self) && self.live_rectify_installations_from(from)
    }

    spec fn neighbors_fixed_for(self, member: HostID, from: nat) -> bool {
        forall |t: nat| from <= t
            ==> #[trigger] self.trace(t).neighbors(member) == self.trace(from).neighbors(member)
    }

    pub(super) closed spec fn neighbors_fixed_from(self, from: nat) -> bool {
        forall |member: HostID| #[trigger] self.trace(from).is_member(member)
            ==> self.neighbors_fixed_for(member, from)
    }

    proof fn neighbor_error_step(self, stable_from: nat, from: nat, at: nat, member: HostID)
        requires
            self.neighbor_repair_from(stable_from, from), from <= at,
            self.trace(from).is_member(member),
        ensures
            self.trace(at + 1).neighbor_error(member) <= self.trace(at).neighbor_error(member),
            self.trace(at + 1).neighbors(member) != self.trace(at).neighbors(member)
                ==> self.trace(at + 1).neighbor_error(member) < self.trace(at).neighbor_error(member),
    {
        hide(at_most_k_until_live_succ);
        hide(SpecState::is_best_succ);
        hide(SpecState::one_live_successor);

        let before = self.trace(at);
        let after = self.trace(at + 1);
        self.same_membership_at(stable_from, at, at + 1);
        broadcast use vstd::set::lemma_set_filter;
        assert forall |id: HostID| #[trigger] after.live_members().contains(id)
            == before.live_members().contains(id) by { assert(after.is_member(id) == before.is_member(id)); };
        assert(after.live_members() =~= before.live_members());
        let (old_successor, old_predecessor) = before.neighbors(member);
        let (new_successor, new_predecessor) = after.neighbors(member);
        assert(before.is_member(old_predecessor) == after.is_member(old_predecessor));
        if before.neighbors(member) == after.neighbors(member) {
            after.neighbor_error_comparison(before, member);
            return;
        }
        self.first_successor_stays_live(stable_from, from, at, member);
        self.same_membership_at(stable_from, from, at);
        self.invariant_holds_at(at);
        assert(before.is_member(member) && after.is_member(member));
        let old = before.host_states.index(member);
        let new = after.host_states.index(member);
        before.live_host_pointer_guards(member);
        let (action, sent) = self.changed_live_host_action(member, at);
        if old_successor != new_successor {
            assert(before.is_member(old_successor));
            new.live_first_successor_moves_closer(&old, before.host_states, action, sent);
            self.first_successor_stays_live(stable_from, from, at + 1, member);
        }
        if old_predecessor != new_predecessor {
            new.live_step_predecessor_effect(&old, before.host_states, action, sent);
            assert(self.rectify_installation_at(at) == Some(new_predecessor));
            assert(self.rectify_installation_at(at).is_some());
            assert(after.is_member(new_predecessor));
        }
        after.neighbor_error_comparison(before, member);
    }

    proof fn neighbor_error_over_time(self, stable_from: nat, from: nat, start: nat, end: nat, member: HostID)
        requires
            self.neighbor_repair_from(stable_from, from), from <= start <= end,
            self.trace(from).is_member(member),
        ensures
            self.trace(end).neighbor_error(member) <= self.trace(start).neighbor_error(member),
            self.trace(end).neighbors(member) != self.trace(start).neighbors(member)
                ==> self.trace(end).neighbor_error(member) < self.trace(start).neighbor_error(member),
        decreases end - start,
    {
        if start < end {
            let prev = (end - 1) as nat;
            self.neighbor_error_over_time(stable_from, from, start, prev, member);
            self.neighbor_error_step(stable_from, from, prev, member);
        }
    }

    spec fn neighbors_fixed_through(self, from: nat, end: nat) -> bool {
        forall |at: nat, member: HostID| from <= at <= end && self.trace(from).is_member(member)
            ==> #[trigger] self.trace(at).neighbors(member) == self.trace(from).neighbors(member)
    }

    /// Each window with a pointer change spends at least one unit of rank.
    proof fn find_fixed_neighbor_window(
        self, stable_from: nat, repair_from: nat, from: nat, span: nat, remaining: nat,
    ) -> (finished: nat)
        requires
            self.neighbor_repair_from(stable_from, repair_from), repair_from <= from,
            self.trace(from).total_neighbor_error(self.trace(repair_from).live_members()) <= remaining,
        ensures
            from <= finished, finished + span <= from + span * (remaining + 1),
            self.neighbors_fixed_through(finished, finished + span),
        decreases remaining,
    {
        let end = from + span;
        if self.neighbors_fixed_through(from, end) {
            assert(span <= span * (remaining + 1)) by (nonlinear_arith);
            return from;
        }
        let (at, member) = choose |at: nat, member: HostID| from <= at <= end
            && self.trace(from).is_member(member)
            && #[trigger] self.trace(at).neighbors(member) != self.trace(from).neighbors(member);
        self.same_membership_at(stable_from, repair_from, from);
        assert(self.trace(repair_from).is_member(member));
        self.neighbor_error_over_time(stable_from, repair_from, from, at, member);
        self.neighbor_error_over_time(stable_from, repair_from, at, end, member);
        let members = self.trace(repair_from).live_members();
        assert forall |id: HostID| #[trigger] members.contains(id) implies
            self.trace(end).neighbor_error(id) <= self.trace(from).neighbor_error(id) by {
            self.neighbor_error_over_time(stable_from, repair_from, from, end, id);
        };
        assert(members.contains(member));
        self.trace(end).total_neighbor_error_comparison(self.trace(from), members);
        assert(remaining > 0);
        let finished = self.find_fixed_neighbor_window(
            stable_from, repair_from, end, span, (remaining - 1) as nat,
        );
        assert(end + span * remaining == from + span * (remaining + 1)) by (nonlinear_arith)
            requires end == from + span;
        finished
    }

    pub(super) proof fn bounded_reciprocal_neighbors(
        self, window: MaintenanceWindow, from: nat, nodes: nat,
    ) -> (finished: nat)
        requires
            self.neighbor_repair_from(window.stable_from, from),
            self.bounded_starts(window), self.bounded_dispatch(window),
            self.trace(window.stable_from).live_members().len() == nodes,
            from + (4 * window.gap) * (2 * nodes * nodes + 1) <= window.end,
        ensures
            from <= finished,
            finished + 4 * window.gap <= from + (4 * window.gap) * (2 * nodes * nodes + 1),
            at_most_k_until_live_succ(finished, 0, self), self.trace(finished).reciprocal_best_successors(),
    {
        self.same_membership_at(window.stable_from, window.stable_from, from);
        let members = self.trace(from).live_members();
        broadcast use vstd::set::lemma_set_filter;
        assert forall |id: HostID| #[trigger] members.contains(id)
            == self.trace(window.stable_from).live_members().contains(id) by {
            assert(self.trace(from).is_member(id) == self.trace(window.stable_from).is_member(id));
        };
        assert(members =~= self.trace(window.stable_from).live_members());
        self.trace(from).total_neighbor_error_bound(members);
        let finished = self.find_fixed_neighbor_window(
            window.stable_from, from, from, 4 * window.gap, 2 * nodes * nodes,
        );
        self.same_membership_at(window.stable_from, from, finished);
        assert forall |member: HostID| #[trigger] self.trace(finished).is_member(member) implies
            (exists |i: int| #[trigger] self.trace(finished).is_best_succ(member, i) && i <= 0) by {
            self.live_first_is_best(from, member);
            self.best_successor_index_at_most(window.stable_from, from, finished, member, 0);
        };
        assert(at_most_k_until_live_succ(finished, 0, self));
        self.fixed_neighbors_are_reciprocal(window, finished);
        finished
    }

    pub(super) proof fn correct_neighbors_stay_fixed(self, stable_from: nat, repair_from: nat, from: nat)
        requires
            self.neighbor_repair_from(stable_from, repair_from), repair_from <= from,
            forall |member: HostID| self.trace(from).is_member(member)
                ==> #[trigger] self.trace(from).has_correct_neighbors(member),
        ensures self.neighbors_fixed_from(from),
    {
        self.same_membership_at(stable_from, repair_from, from);
        assert forall |member: HostID| #[trigger] self.trace(from).is_member(member)
            implies self.neighbors_fixed_for(member, from) by {
            self.trace(from).correct_neighbors_have_zero_error(member);
            assert forall |at: nat| from <= at implies
                #[trigger] self.trace(at).neighbors(member) == self.trace(from).neighbors(member) by {
                self.neighbor_error_over_time(stable_from, repair_from, from, at, member);
            };
        };
    }

    proof fn window_neighbors_at(self, window: MaintenanceWindow, from: nat, at: nat, member: HostID)
        requires
            self.neighbors_fixed_through(from, from + 4 * window.gap),
            from <= at <= from + 4 * window.gap, self.trace(from).is_member(member),
        ensures self.trace(at).neighbors(member) == self.trace(from).neighbors(member),
    {
        assert(self.trace(at).neighbors(member) == self.trace(from).neighbors(member));
    }

    pub(super) proof fn fixed_neighbors_at(self, from: nat, at: nat, member: HostID)
        requires
            self.neighbors_fixed_from(from), from <= at, self.trace(from).is_member(member),
        ensures self.trace(at).neighbors(member) == self.trace(from).neighbors(member),
    {
        assert(self.neighbors_fixed_for(member, from));
    }

    proof fn changed_live_host_action(self, member: HostID, at: nat)
        -> (effect: (HostAction, Option<Packet>))
        requires
            self.is_valid(), self.trace(at).is_member(member),
            self.trace(at).host_states.index(member) != self.trace(at + 1).host_states.index(member),
        ensures
            (self.actions)(at) matches SystemAction::Host { id, action, sent, .. }
                && id == member && (action, sent) == effect,
            self.trace(at + 1).host_states.index(member).step_with_action(
                &self.trace(at).host_states.index(member), self.trace(at).host_states, effect.0, effect.1,
            ),
            self.trace(at + 1).host_states.index(member).id() == member,
    {
        broadcast use vstd::map::group_map_lemmas;

        assert(self.valid_step_at(at));
        let before = self.trace(at);
        let after = self.trace(at + 1);
        assert(before.host_states.contains_key(member));
        match (self.actions)(at) {
            SystemAction::Host { id, action, sent, .. } => {
                assert(id == member);
                (action, sent)
            },
            SystemAction::Register { id } => {
                assert(after.registers_host(before, id));
                assert(id != member);
                assert(after.host_states.index(member) == before.host_states.index(member));
                assert(false);
                arbitrary()
            },
            SystemAction::Stutter => {
                assert(false);
                arbitrary()
            },
        }
    }

    pub(super) proof fn request_completion_action(
        self, member: HostID, at: nat, pending: spec_fn(HostState) -> bool,
    ) -> (effect: (HostAction, Option<Packet>))
        requires
            self.is_valid(), self.trace(at).is_member(member),
            pending(self.trace(at).host_states.index(member)),
            !pending(self.trace(at + 1).host_states.index(member)),
        ensures
            (self.actions)(at) matches SystemAction::Host { id, action, sent, .. }
                && id == member && (action, sent) == effect,
            self.trace(at + 1).host_states.index(member).step_with_action(
                &self.trace(at).host_states.index(member), self.trace(at).host_states, effect.0, effect.1,
            ),
            self.trace(at + 1).host_states.index(member).id() == member,
    {
        self.changed_live_host_action(member, at)
    }

    // A fresh stabilization on a fixed edge must notify its existing successor.
    proof fn fixed_edge_notifies(self, window: MaintenanceWindow, fixed_from: nat, member: HostID) -> (notified: nat)
        requires
            self.is_valid(), self.bounded_starts(window), self.bounded_dispatch(window), self.membership_stable_from(window.stable_from),
            window.stable_from <= fixed_from, self.neighbors_fixed_through(fixed_from, fixed_from + 4 * window.gap),
            fixed_from + 4 * window.gap <= window.end,
            self.trace(fixed_from).is_member(member), self.trace(fixed_from).is_best_succ(member, 0),
        ensures
            fixed_from <= notified < fixed_from + 2 * window.gap,
            (self.actions)(notified).sent_packet() matches Some(packet)
                && packet.rectify_trigger().is_some()
                && packet.endpoints() == (member, self.trace(fixed_from).neighbors(member).0),
            ({
                let state = self.trace(fixed_from);
                let successor = state.neighbors(member).0;
                let predecessor = state.neighbors(successor).1;
                !state.is_member(predecessor) || !between(member, predecessor, successor)
            }),
    {
        let fixed = self.trace(fixed_from);
        let successor = fixed.neighbors(member).0;
        let predecessor = fixed.neighbors(successor).1;
        let start = self.stabilization_at_or_after(window, fixed_from, member);
        self.same_membership_at(window.stable_from, fixed_from, start);
        assert(self.trace(start).is_member(member));
        self.stabilization_starts_request(member, start);
        self.window_neighbors_at(window, fixed_from, start, member);
        let request_id = self.trace(start).host_states.index(member).request_counter();
        self.same_membership_at(window.stable_from, fixed_from, start + 1);
        let next_start = self.stabilization_at_or_after(window, start + 1, member);
        self.stabilization_starts_request(member, next_start);

        // The next start witnesses completion of both queries from this stabilization.
        let pending = |host: HostState| host.pending_successor_request() == Some((successor, request_id));
        let finish = self.pending_request_completion(member, pending, start + 1, next_start);
        self.same_membership_at(window.stable_from, fixed_from, finish);
        self.same_membership_at(window.stable_from, fixed_from, finish + 1);
        assert(self.trace(finish).is_member(member) && self.trace(finish + 1).is_member(member));
        assert(self.trace(finish).is_member(successor));
        let (action, sent) = self.request_completion_action(member, finish, pending);
        let before = self.trace(finish).host_states;
        let new = self.trace(finish + 1).host_states.index(member);
        new.completed_successor_request_effect(
            &before.index(member), before, action, sent, successor, request_id,
        );
        assert(!(action is Timeout));
        let reply = action.received_packet().unwrap();
        assert(action == HostAction::HandlePacket { packet: reply });
        let reply_at = self.query_reply_origin(start, finish, member, successor, request_id, reply);
        self.window_neighbors_at(window, fixed_from, reply_at, successor);
        assert(reply.message() matches Message::StabilizeFromSuccessorReply { prdc, .. } && prdc == predecessor);
        new.successor_reply_continues_stabilization(&before.index(member), before, reply, sent);
        if !between(member, predecessor, successor) {
            assert(sent.is_some() && sent.unwrap().endpoints() == (member, successor));
            finish
        } else {
            let pending = |host: HostState| host.pending_predecessor_request() == Some(predecessor);
            assert(new.pending_predecessor_request() == Some(predecessor));
            assert(self.trace(next_start).host_states.index(member).pending_predecessor_request().is_none());
            assert(finish + 1 < next_start);
            let probe = self.pending_request_completion(member, pending, finish + 1, next_start);
            self.same_membership_at(window.stable_from, fixed_from, probe);
            self.same_membership_at(window.stable_from, fixed_from, probe + 1);
            assert(self.trace(probe).is_member(member) && self.trace(probe + 1).is_member(member));
            let (action, sent) = self.request_completion_action(member, probe, pending);
            let before = self.trace(probe).host_states;
            self.trace(probe + 1).host_states.index(member).completed_predecessor_request_effect(
                &before.index(member), before, action, sent, predecessor,
            );
            self.window_neighbors_at(window, fixed_from, probe, member);
            self.window_neighbors_at(window, fixed_from, probe + 1, member);
            assert(predecessor != successor);
            assert(action is Timeout);
            assert(!self.trace(probe).is_member(predecessor));
            assert(!fixed.is_member(predecessor));
            assert(sent.is_some() && sent.unwrap().endpoints() == (member, successor));
            probe
        }
    }

    proof fn fixed_edge_is_reciprocal(self, window: MaintenanceWindow, fixed_from: nat, member: HostID)
        requires
            self.is_valid(), self.bounded_starts(window), self.bounded_dispatch(window), self.membership_stable_from(window.stable_from),
            window.stable_from <= fixed_from, self.neighbors_fixed_through(fixed_from, fixed_from + 4 * window.gap),
            fixed_from + 4 * window.gap <= window.end,
            self.trace(fixed_from).is_member(member), self.trace(fixed_from).is_best_succ(member, 0),
            self.trace(fixed_from).neighbors(member).0 != member,
        ensures self.trace(fixed_from).neighbors(self.trace(fixed_from).neighbors(member).0).1 == member,
    {
        let fixed = self.trace(fixed_from);
        let successor = fixed.neighbors(member).0;
        let predecessor = fixed.neighbors(successor).1;
        let notified = self.fixed_edge_notifies(window, fixed_from, member);
        let packet = (self.actions)(notified).sent_packet().unwrap();
        self.same_membership_at(window.stable_from, fixed_from, notified + 1);
        assert(self.trace(notified + 1).is_member(member) && self.trace(notified + 1).is_member(successor));
        let handled = self.bounded_rectify_send_is_handled(window, notified, packet);
        self.window_neighbors_at(window, fixed_from, handled, successor);
        assert(self.valid_step_at(handled));
        let before = self.trace(handled).host_states;
        let sent = (self.actions)(handled).sent_packet();
        self.trace(handled + 1).host_states.index(successor).handled_rectify_trigger_effect(
            &before.index(successor), before, packet, sent,
        );

        // Rectification must finish before the recipient can start its next stabilization.
        let request_id = before.index(successor).request_counter();
        let request = (predecessor, request_id, member);
        self.same_membership_at(window.stable_from, fixed_from, handled + 1);
        let next_start = self.stabilization_at_or_after(window, handled + 1, successor);
        self.stabilization_starts_request(successor, next_start);
        let pending = |host: HostState| host.pending_rectify_request() == Some(request);
        assert(!pending(self.trace(next_start).host_states.index(successor)));
        let finish = self.pending_request_completion(successor, pending, handled + 1, next_start);
        self.same_membership_at(window.stable_from, fixed_from, finish);
        self.same_membership_at(window.stable_from, fixed_from, finish + 1);
        assert(self.trace(finish).is_member(successor) && self.trace(finish + 1).is_member(successor));
        let (action, sent) = self.request_completion_action(successor, finish, pending);
        let before = self.trace(finish).host_states;
        self.trace(finish + 1).host_states.index(successor).completed_rectify_request_effect(
            &before.index(successor), before, action, sent, request,
        );
        self.window_neighbors_at(window, fixed_from, finish + 1, successor);
        if !(action is Timeout) && predecessor != member {
            let reply = action.received_packet().unwrap();
            let reply_at = self.query_reply_origin(handled, finish, successor, predecessor, request_id, reply);
            self.same_membership_at(window.stable_from, fixed_from, reply_at);
            assert(fixed.is_member(predecessor));
            assert(!between(member, predecessor, successor));
            assert(between(predecessor, member, successor));
        }
        assert(self.trace(finish + 1).host_states.index(successor).predecessor() == member
            || predecessor == member);
    }

    proof fn fixed_neighbors_are_reciprocal(self, window: MaintenanceWindow, from: nat)
        requires
            self.is_valid(), self.bounded_starts(window), self.bounded_dispatch(window), self.membership_stable_from(window.stable_from),
            self.invariant_preservation_assumptions(), window.stable_from <= from,
            self.neighbors_fixed_through(from, from + 4 * window.gap),
            from + 4 * window.gap <= window.end, at_most_k_until_live_succ(from, 0, self),
        ensures self.trace(from).reciprocal_best_successors(),
    {
        hide(SpecExecution::bounded_starts);
        hide(SpecExecution::bounded_dispatch);
        hide(SpecExecution::neighbors_fixed_through);
        hide(SpecExecution::membership_stable_from);
        hide(at_most_k_until_live_succ);

        broadcast use vstd::seq::group_seq_axioms;

        let state = self.trace(from);
        self.invariant_holds_at(from);
        state.well_formed_hosts_have_fixed_successor_lengths();
        state.invariant_implies_successor_list_properties();
        assert forall |member: HostID| state.is_member(member) implies
            #[trigger] state.best_succ(member) matches Some(successor)
                && state.host_states.index(successor).predecessor() == member by {
            self.live_first_is_best(from, member);
            state.first_successor_is_not_self(member);
            self.fixed_edge_is_reciprocal(window, from, member);
        };
    }
}

}
