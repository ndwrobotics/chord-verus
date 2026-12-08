//! Ideal ring states and the eventual convergence claim.

mod rectification;
mod neighbors;
mod successor_lists;
mod progress;
mod routing;

pub(crate) use progress::MaintenanceWindow;

use super::{SpecExecution, SpecState, SystemAction};
use crate::{
    hosts::{HostAction, HostState, Message, Packet, R},
    ring::{between, HostID},
};
use vstd::prelude::*;

verus! {

spec fn at_most_k_until_live_succ(t: nat, k: nat, execution: SpecExecution) -> bool {
    let state = execution.trace(t);
    forall |h: HostID| #[trigger] state.is_member(h)
        ==> exists |j: int| #[trigger] state.is_best_succ(h, j) && j <= k
}

impl SpecState {
    pub(crate) open spec fn live_members(self) -> Set<HostID> {
        self.host_states.dom().filter(|id: HostID| self.is_member(id))
    }

    spec fn has_correct_neighbors(self, member: HostID) -> bool {
        let host = self.host_states.index(member);
        let successor = host.successors()[0];
        let predecessor = host.predecessor();
        self.is_member(successor)
            && self.is_member(predecessor)
            && (forall |p: HostID| self.is_member(p)
                ==> !(#[trigger] between(member, p, successor)))
            && (forall |p: HostID| self.is_member(p)
                ==> !(#[trigger] between(predecessor, p, member)))
    }

    pub closed spec fn is_ideal(self) -> bool {
        forall |member: HostID| self.is_member(member) ==> {
            let host: HostState = self.host_states.index(member);
            let successors = host.successors();
            let first_successor_id: HostID = successors[0];
            successors.len() == R
                && self.has_correct_neighbors(member)
                && (forall |s: HostID| #[trigger] successors.contains(s) ==> self.is_member(s))
                && successors[1..] == self.host_states.index(first_successor_id).successors()[..R - 1]
        }
    }

    /// Four live members with clockwise neighbor lists are already ideal.
    pub(crate) proof fn ideal_four_node_ring(self, a: HostID, b: HostID, c: HostID, d: HostID)
        requires
            a.value < b.value < c.value < d.value,
            self.host_states.dom() == set![a, b, c, d],
            self.is_member(a), self.is_member(b), self.is_member(c), self.is_member(d),
            self.host_states.index(a).successors() == seq![b, c, d],
            self.host_states.index(b).successors() == seq![c, d, a],
            self.host_states.index(c).successors() == seq![d, a, b],
            self.host_states.index(d).successors() == seq![a, b, c],
            self.host_states.index(a).predecessor() == d,
            self.host_states.index(b).predecessor() == a,
            self.host_states.index(c).predecessor() == b,
            self.host_states.index(d).predecessor() == c,
        ensures self.is_ideal(),
    {
        broadcast use vstd::map::group_map_lemmas;
        broadcast use vstd::seq::group_seq_axioms;
        broadcast use vstd::set::group_set_lemmas;

        assert forall |member: HostID| #[trigger] self.is_member(member)
            implies self.has_correct_neighbors(member) by {
            assert(member == a || member == b || member == c || member == d);
            let (successor, predecessor) = self.neighbors(member);
            assert forall |other: HostID| self.is_member(other) implies
                !(#[trigger] between(member, other, successor))
                && !(#[trigger] between(predecessor, other, member)) by {
                assert(other == a || other == b || other == c || other == d);
            };
        };
        assert(self.is_ideal()) by {
            assert forall |member: HostID| self.is_member(member) implies ({
                let list = self.host_states.index(member).successors();
                list.len() == R
                    && self.has_correct_neighbors(member)
                    && (forall |id: HostID| #[trigger] list.contains(id) ==> self.is_member(id))
                    && list[1..] == self.host_states.index(list[0]).successors()[..R - 1]
            }) by {
                assert(member == a || member == b || member == c || member == d);
                let list = self.host_states.index(member).successors();
                assert(list[1..] =~= self.host_states.index(list[0]).successors()[..R - 1]);
            };
        };
    }

    /// An ideal ring exposes a live first successor that skips no live member.
    pub(crate) proof fn ideal_first_successor(self, member: HostID)
        requires self.is_ideal(), self.is_member(member),
        ensures self.is_immediate_successor(member, self.first_successor(member)),
    {
    }

    proof fn ordered_reciprocal_neighbors_are_correct(self, member: HostID)
        requires
            self.one_live_successor(), self.ordered_ring(), self.reciprocal_best_successors(),
            forall |id: HostID| self.is_member(id) ==> #[trigger] self.is_ring_member(id),
            self.is_member(member), self.is_member(self.neighbors(member).0),
            self.best_succ(member) == Some(self.neighbors(member).0),
        ensures self.has_correct_neighbors(member),
    {
        hide(SpecState::one_live_successor);
        hide(SpecState::best_succ);

        let successor = self.neighbors(member).0;
        let (predecessor, _) = self.ring_predecessor(member);
        assert(self.is_member(predecessor));
        assert(self.is_ring_member(predecessor));
        assert(self.neighbors(member).1 == predecessor);
        assert forall |id: HostID| self.is_member(id) implies
            !(#[trigger] between(member, id, successor)) && !(#[trigger] between(predecessor, id, member)) by {
            assert(self.is_ring_member(id));
            self.ordered_edge_skips_no_ring_member(member, successor, id);
            self.ordered_edge_skips_no_ring_member(predecessor, member, id);
        };
    }

    proof fn transfer_correct_neighbors(self, other: Self, member: HostID)
        requires
            self.has_correct_neighbors(member), self.neighbors(member) == other.neighbors(member),
            forall |id: HostID| #[trigger] other.is_member(id) == self.is_member(id),
        ensures other.has_correct_neighbors(member),
    {
        let (successor, predecessor) = self.neighbors(member);
        assert(other.is_member(successor) && other.is_member(predecessor));
        assert forall |id: HostID| other.is_member(id) implies
            !(#[trigger] between(member, id, successor)) && !(#[trigger] between(predecessor, id, member)) by {
            assert(self.is_member(id));
        };
    }
}

impl SpecExecution {
    pub(crate) open spec fn is_join(self, t: nat) -> bool {
        let before = self.trace(t);
        let after = self.trace(t + 1);
        exists |id: HostID| !before.is_member(id) && #[trigger] after.is_member(id)
    }

    pub(crate) open spec fn is_fail(self, t: nat) -> bool {
        let before = self.trace(t);
        let after = self.trace(t + 1);
        exists |id: HostID| #[trigger] before.is_member(id) && !after.is_member(id)
    }

    pub(crate) open spec fn membership_stable_from(self, start: nat) -> bool {
        forall |t: nat| start <= t ==> !#[trigger] self.is_join(t) && !self.is_fail(t)
    }

    pub(crate) closed spec fn ideal_from(self, start: nat) -> bool {
        forall |t: nat| start <= t ==> #[trigger] self.trace(t).is_ideal()
    }

    pub(crate) proof fn ideal_at(self, at: nat, start: nat)
        requires self.ideal_from(start), start <= at,
        ensures self.trace(at).is_ideal(),
    {
    }

    /// The execution reaches an ideal state and stays ideal thereafter.
    pub closed spec fn eventually_ideal(self) -> bool {
        exists |t: nat| #[trigger] self.ideal_from(t)
    }

    pub(crate) open spec fn dispatches_send(self, dispatch_at: nat, sent_at: nat) -> bool {
        match (self.actions)(dispatch_at) {
            SystemAction::Host { action, received_from: Some(origin), .. } =>
                origin == sent_at && (action is HandlePacket || action.is_discard()),
            _ => false,
        }
    }

    pub(crate) open spec fn starts_stabilization(self, id: HostID, at: nat) -> bool {
        match (self.actions)(at) {
            SystemAction::Host { id: host, action, .. } => host == id && action is StartStabilize,
            _ => false,
        }
    }

    proof fn same_membership_step(self, at: nat)
        requires !self.is_join(at), !self.is_fail(at),
        ensures forall |id: HostID| #[trigger] self.trace(at + 1).is_member(id) == self.trace(at).is_member(id),
    {
        let before = self.trace(at);
        let after = self.trace(at + 1);
        assert forall |id: HostID| #[trigger] after.is_member(id) == before.is_member(id) by {
            if !before.is_member(id) && after.is_member(id) {
                assert(self.is_join(at));
            } else if before.is_member(id) && !after.is_member(id) {
                assert(self.is_fail(at));
            }
        }
    }

    pub(crate) proof fn same_membership_at(self, stable_from: nat, from: nat, to: nat)
        requires self.membership_stable_from(stable_from), stable_from <= from <= to,
        ensures forall |id: HostID| #[trigger] self.trace(to).is_member(id) == self.trace(from).is_member(id),
        decreases to - from,
    {
        if from < to {
            let prev = (to - 1) as nat;
            self.same_membership_at(stable_from, from, prev);
            self.same_membership_step(prev);
            assert forall |id: HostID| #[trigger] self.trace(to).is_member(id)
                == self.trace(from).is_member(id) by {
                assert(self.trace(prev + 1).is_member(id) == self.trace(prev).is_member(id));
                assert(self.trace(prev).is_member(id) == self.trace(from).is_member(id));
            }
        }
    }

    proof fn stabilization_at_or_after(self, window: MaintenanceWindow, from: nat, id: HostID) -> (at: nat)
        requires
            self.bounded_starts(window), window.stable_from <= from, from + window.gap <= window.end,
            self.trace(from).is_member(id),
        ensures from <= at < from + window.gap, self.starts_stabilization(id, at),
    {
        choose |at: nat| from <= at < from + window.gap && #[trigger] self.starts_stabilization(id, at)
    }

    proof fn request_counter_does_not_decrease(self, id: HostID, from: nat, to: nat)
        requires self.is_valid(), from <= to, self.trace(from).host_states.contains_key(id),
        ensures
            self.trace(to).host_states.contains_key(id),
            self.trace(from).host_states.index(id).request_counter()
                <= self.trace(to).host_states.index(id).request_counter(),
        decreases to - from,
    {
        broadcast use vstd::map::group_map_lemmas;

        if from < to {
            let prev = (to - 1) as nat;
            self.request_counter_does_not_decrease(id, from, prev);
            assert(self.valid_step_at(prev));
            if let SystemAction::Host { id: acting, action, sent, .. } = (self.actions)(prev) {
                if acting == id {
                    self.trace(to).host_states.index(id).host_action_preserves_request_counter(
                        &self.trace(prev).host_states.index(id), self.trace(prev).host_states, action, sent,
                    );
                }
            }
        }
    }

    proof fn pending_request_completion(
        self, id: HostID, pending: spec_fn(HostState) -> bool, from: nat, until: nat,
    ) -> (at: nat)
        requires
            from < until,
            pending(self.trace(from).host_states.index(id)),
            !pending(self.trace(until).host_states.index(id)),
        ensures
            from <= at < until,
            pending(self.trace(at).host_states.index(id)),
            !pending(self.trace(at + 1).host_states.index(id)),
        decreases until - from,
    {
        let next = from + 1;
        if !pending(self.trace(next).host_states.index(id)) {
            from
        } else {
            self.pending_request_completion(id, pending, next, until)
        }
    }

    proof fn query_reply_origin(
        self, start: nat, finish: nat, member: HostID, peer: HostID, request_id: nat, reply: Packet,
    ) -> (reply_at: nat)
        requires
            self.is_valid(), start <= finish,
            request_id == self.trace(start).host_states.index(member).request_counter(),
            (self.actions)(finish) matches SystemAction::Host { action, .. }
                && action.received_packet() == Some(reply),
            reply.endpoints() == (peer, member), reply.reply_id() == Some(request_id),
        ensures
            start <= reply_at < finish, self.trace(reply_at).is_member(peer),
            reply.stabilization_reply() matches Some((_, snapshot))
                ==> snapshot == self.trace(reply_at).host_states.index(peer).successors(),
            reply.message() matches Message::StabilizeFromSuccessorReply { prdc, .. }
                ==> self.trace(reply_at).host_states.index(peer).predecessor() == prdc,
    {
        assert(self.valid_step_at(finish));
        let reply_at = match (self.actions)(finish) {
            SystemAction::Host { received_from: Some(origin), .. } => origin,
            _ => {
                assert(false);
                return 0;
            },
        };
        assert(self.valid_step_at(reply_at));
        let (responder, respond, reply, received_from) = match (self.actions)(reply_at) {
            SystemAction::Host { id, action, sent: Some(packet), received_from } =>
                (id, action, packet, received_from),
            _ => {
                assert(false);
                return 0;
            },
        };
        let before_reply = self.trace(reply_at);
        self.trace(reply_at + 1).host_states.index(responder).sent_query_reply_answers_request(
            &before_reply.host_states.index(responder), before_reply.host_states, respond, reply,
        );
        assert(responder == peer && before_reply.is_member(peer));
        assert(received_from.is_some());
        let request_at = received_from.unwrap();
        assert(self.valid_step_at(request_at));
        match (self.actions)(request_at) {
            SystemAction::Host { id, action, sent: Some(request), .. } => {
                let before_request = self.trace(request_at);
                let after_request = self.trace(request_at + 1);
                after_request.host_states.index(id).sent_query_uses_allocated_id(
                    &before_request.host_states.index(id), before_request.host_states, action, request,
                );
                assert(id == member);
                // The pending ID was fresh at start, so its request could not have been sent earlier.
                if request_at < start {
                    self.request_counter_does_not_decrease(member, request_at + 1, start);
                    assert(false);
                }
            },
            _ => assert(false),
        }
        reply_at
    }

    proof fn best_successor_index_at_most(
        self, stable_from: nat, from: nat, to: nat, id: HostID, index: int,
    ) -> (new_index: int)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(), self.membership_stable_from(stable_from),
            stable_from <= from <= to,
            self.trace(from).is_member(id), self.trace(from).is_best_succ(id, index),
        ensures self.trace(to).is_best_succ(id, new_index), new_index <= index,
        decreases to - from,
    {
        if from == to {
            index
        } else {
            let prev = (to - 1) as nat;
            let prev_index = self.best_successor_index_at_most(stable_from, from, prev, id, index);
            self.same_membership_at(stable_from, from, prev);
            self.same_membership_at(stable_from, prev, to);
            self.invariant_holds_at(prev);
            self.covered_non_join_step(prev);
            self.trace(to).best_successor_index_does_not_increase(self.trace(prev), id, prev_index)
        }
    }

    proof fn stabilization_starts_request(self, id: HostID, at: nat)
        requires self.is_valid(), self.starts_stabilization(id, at),
        ensures
            self.trace(at).host_states.index(id).pending_successor_request().is_none(),
            self.trace(at).host_states.index(id).pending_predecessor_request().is_none(),
            self.trace(at).host_states.index(id).pending_rectify_candidate().is_none(),
            self.trace(at).host_states.index(id).pending_rectify_request().is_none(),
            self.trace(at + 1).host_states.index(id).pending_successor_request() == Some((
                self.trace(at).host_states.index(id).successors()[0],
                self.trace(at).host_states.index(id).request_counter(),
            )),
    {
        assert(self.valid_step_at(at));
        if let SystemAction::Host { sent, .. } = (self.actions)(at) {
            let before = self.trace(at);
            self.trace(at + 1).host_states.index(id).start_stabilization_requests_first_successor(
                &before.host_states.index(id), before.host_states, sent,
            );
        }
    }

    proof fn stabilization_improves_bound(
        self, window: MaintenanceWindow, from: nat, id: HostID, bound: nat,
    ) -> (finished: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            self.membership_stable_from(window.stable_from), self.bounded_starts(window), self.bounded_dead_requests(window),
            window.stable_from <= from, from + 2 * window.gap <= window.end, self.trace(from).is_member(id), bound > 0,
            exists |i: int| #[trigger] self.trace(from).is_best_succ(id, i) && i <= bound,
        ensures
            from <= finished <= from + 2 * window.gap,
            exists |i: int| #[trigger] self.trace(finished).is_best_succ(id, i) && i < bound,
    {
        broadcast use vstd::map::group_map_lemmas;
        broadcast use vstd::seq::group_seq_axioms;

        let start = self.stabilization_at_or_after(window, from, id);
        self.stabilization_starts_request(id, start);
        let initial_host = self.trace(start).host_states.index(id);
        let query = (initial_host.successors()[0], initial_host.request_counter());

        self.same_membership_at(window.stable_from, from, start + 1);
        assert(self.trace(start + 1).is_member(id));
        let until = if !self.trace(start + 1).is_member(query.0) {
            // A dead peer has a deadline for retiring this request.
            let request = self.trace(start + 1).host_states.index(id).pending_request;
            assert(request matches Some((peer, _)) && peer == query.0) by {
                reveal(HostState::pending_successor_request);
            };
            assert(self.has_request_to_dead_peer(id, start + 1));
            let at = choose |at: nat| start + 1 < at <= start + 1 + window.gap
                && #[trigger] self.request_retired(id, start + 1, at);
            assert(self.trace(at).host_states.index(id).pending_successor_request() != Some(query)) by {
                reveal(HostState::pending_successor_request);
            };
            at
        } else {
            // The next successful start requires the current query to have retired.
            let next_start = self.stabilization_at_or_after(window, start + 1, id);
            self.stabilization_starts_request(id, next_start);
            assert(start + 1 < next_start);
            next_start
        };
        let finish = self.pending_request_completion(
            id, |host: HostState| host.pending_successor_request() == Some(query), start + 1, until,
        );
        let before = self.trace(finish);
        let after = self.trace(finish + 1);
        self.same_membership_at(window.stable_from, from, finish);
        self.same_membership_at(window.stable_from, from, finish + 1);
        assert(before.is_member(id) && after.is_member(id));

        assert(self.valid_step_at(finish));
        let (action, sent) = match (self.actions)(finish) {
            SystemAction::Host { id: acting, action, sent, .. } => {
                assert(acting == id);
                (action, sent)
            },
            _ => {
                assert(false);
                return finish + 1;
            },
        };
        let old_host = before.host_states.index(id);
        let new_host = after.host_states.index(id);
        new_host.completed_successor_request_effect(&old_host, before.host_states, action, sent, query.0, query.1);
        let witness = if action is Timeout {
            let initial_index = choose |i: int| #[trigger] self.trace(from).is_best_succ(id, i) && i <= bound;
            let index = self.best_successor_index_at_most(window.stable_from, from, finish, id, initial_index);
            assert(index > 0);
            assert(new_host.successors()[index - 1] == old_host.successors()[index]);
            assert(after.is_member(new_host.successors()[index - 1]));
            index - 1
        } else {
            let reply = action.received_packet().unwrap();
            let reply_at = self.query_reply_origin(start, finish, id, query.0, query.1, reply);
            self.same_membership_at(window.stable_from, reply_at, finish + 1);
            0
        };
        let index = after.first_live_successor_at_or_before(id, witness);
        assert(index < bound);
        finish + 1
    }

    // If initially every host has at most `bound` dead hosts until the first live host
    // on their successor list, eventually every host will have at most `bound - 1` dead hosts
    // until the first live host on their successor list.
    proof fn stabilization_round_finishes(
        self, window: MaintenanceWindow, from: nat, bound: nat, members: Set<HostID>,
    ) -> (finished: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            self.membership_stable_from(window.stable_from), self.bounded_starts(window), self.bounded_dead_requests(window),
            window.stable_from <= from, from + 2 * window.gap <= window.end, bound > 0, at_most_k_until_live_succ(from, bound, self),
            forall |id: HostID| #[trigger] members.contains(id) ==> self.trace(from).is_member(id),
        ensures
            from <= finished <= from + 2 * window.gap,
            forall |id: HostID| #[trigger] members.contains(id)
                ==> exists |i: int| #[trigger] self.trace(finished).is_best_succ(id, i) && i < bound,
        decreases members.len(),
    {
        broadcast use vstd::set::group_set_lemmas;

        if members.len() == 0 {
            from
        } else {
            vstd::set::lemma_set_choose_len(members);
            let member = members.choose();
            assert(self.trace(from).is_member(member));
            let member_finished = self.stabilization_improves_bound(window, from, member, bound);
            let others = members.remove(member);
            let others_finished = self.stabilization_round_finishes(window, from, bound, others);
            let finished = if member_finished < others_finished { others_finished } else { member_finished };
            assert forall |id: HostID| #[trigger] members.contains(id) implies
                (exists |i: int| #[trigger] self.trace(finished).is_best_succ(id, i) && i < bound) by {
                let earlier = if id == member {
                    member_finished
                } else {
                    assert(others.contains(id));
                    others_finished
                };
                let i = choose |i: int| #[trigger] self.trace(earlier).is_best_succ(id, i) && i < bound;
                self.same_membership_at(window.stable_from, from, earlier);
                assert(self.trace(earlier).is_member(id));
                self.best_successor_index_at_most(window.stable_from, earlier, finished, id, i);
            }
            finished
        }
    }

    proof fn reciprocal_snapshot_is_correct(self, at: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            at_most_k_until_live_succ(at, 0, self), self.trace(at).reciprocal_best_successors(),
        ensures forall |member: HostID| self.trace(at).is_member(member)
            ==> #[trigger] self.trace(at).has_correct_neighbors(member),
    {
        hide(at_most_k_until_live_succ);
        hide(SpecState::one_live_successor);
        hide(SpecState::best_succ);

        let state = self.trace(at);
        self.invariant_holds_at(at);
        state.well_formed_hosts_have_fixed_successor_lengths();
        state.reciprocity_puts_all_members_on_ring();
        state.invariant_implies_ring_properties();
        assert forall |member: HostID| state.is_member(member)
            implies #[trigger] state.has_correct_neighbors(member) by {
            self.live_first_is_best(at, member);
            state.ordered_reciprocal_neighbors_are_correct(member);
        };
    }

    proof fn fixed_correct_neighbors_remain_correct(self, stable_from: nat, from: nat)
        requires
            self.membership_stable_from(stable_from), stable_from <= from,
            self.neighbors_fixed_from(from),
            forall |member: HostID| self.trace(from).is_member(member)
                ==> #[trigger] self.trace(from).has_correct_neighbors(member),
        ensures forall |t: nat, member: HostID| from <= t && #[trigger] self.trace(t).is_member(member)
            ==> self.trace(t).has_correct_neighbors(member),
    {
        let fixed = self.trace(from);
        assert forall |t: nat, member: HostID| from <= t && #[trigger] self.trace(t).is_member(member)
            implies self.trace(t).has_correct_neighbors(member) by {
            self.same_membership_at(stable_from, from, t);
            self.fixed_neighbors_at(from, t, member);
            fixed.transfer_correct_neighbors(self.trace(t), member);
        };
    }
}

/// Each round removes one possible dead entry ahead of a live successor.
proof fn bounded_live_first_successors(execution: SpecExecution, window: MaintenanceWindow, rounds: nat)
    -> (finished: nat)
    requires
        execution.is_valid(), execution.bounded_starts(window), execution.bounded_dead_requests(window),
        execution.membership_stable_from(window.stable_from), execution.invariant_preservation_assumptions(),
        rounds <= R - 1, window.stable_from + 2 * rounds * window.gap <= window.end,
    ensures
        window.stable_from <= finished <= window.stable_from + 2 * rounds * window.gap,
        at_most_k_until_live_succ(finished, (R - 1 - rounds) as nat, execution),
    decreases rounds,
{
    broadcast use vstd::set::lemma_set_filter;

    if rounds == 0 {
        let from = window.stable_from;
        execution.invariant_holds_at(from);
        let state = execution.trace(from);
        state.well_formed_hosts_have_fixed_successor_lengths();
        assert forall |id: HostID| #[trigger] state.is_member(id) implies
            (exists |i: int| #[trigger] state.is_best_succ(id, i) && i <= R - 1) by {
            let index = state.best_successor_is_live(id);
            assert(index <= R - 1);
        };
        from
    } else {
        let previous = (rounds - 1) as nat;
        assert(2 * previous * window.gap + 2 * window.gap == 2 * rounds * window.gap)
            by (nonlinear_arith) requires previous + 1 == rounds;
        let from = bounded_live_first_successors(execution, window, previous);
        let bound = (R - 1 - previous) as nat;
        let members = execution.trace(from).live_members();
        let finished = execution.stabilization_round_finishes(window, from, bound, members);
        execution.same_membership_at(window.stable_from, from, finished);
        assert forall |id: HostID| #[trigger] execution.trace(finished).is_member(id) implies
            (exists |i: int| #[trigger] execution.trace(finished).is_best_succ(id, i) && i <= R - 1 - rounds) by {
            assert(members.contains(id));
            let i = choose |i: int| #[trigger] execution.trace(finished).is_best_succ(id, i) && i < bound;
            assert(i <= R - 1 - rounds);
        };
        finished
    }
}

/// Global edges sufficient for a stable ring with `nodes` live members.
pub(crate) open spec fn stabilization_steps(nodes: nat, gap: nat) -> nat {
    2 * (2 * ((R - 1) as nat) * gap) + (4 * gap) * (2 * nodes * nodes + 1)
}

/// A valid execution reaches an ideal suffix by the maintenance deadline.
pub(crate) proof fn protocol_convergence(execution: SpecExecution, window: MaintenanceWindow) -> (finished: nat)
    requires
        execution.is_valid(),
        execution.bounded_maintenance(window),
        execution.membership_stable_from(window.stable_from),
        execution.invariant_preservation_assumptions(),
        window.stable_from
            + stabilization_steps(execution.trace(window.stable_from).live_members().len(), window.gap)
            <= window.end,
    ensures
        window.stable_from <= finished <= window.stable_from
            + stabilization_steps(execution.trace(window.stable_from).live_members().len(), window.gap),
        execution.ideal_from(finished),
        execution.eventually_ideal(),
{
    let stable_from = window.stable_from;
    let nodes = execution.trace(stable_from).live_members().len();
    let gap = window.gap;
    let list_steps = 2 * ((R - 1) as nat) * gap;
    let neighbor_steps = (4 * gap) * (2 * nodes * nodes + 1);
    assert(stabilization_steps(nodes, gap) == 2 * list_steps + neighbor_steps);
    assert(list_steps == 4 * gap);
    let from = stable_from + list_steps;
    let live_heads = bounded_live_first_successors(execution, window, (R - 1) as nat);
    execution.bounded_live_rectify_installations(window);

    execution.same_membership_at(stable_from, live_heads, from);
    assert forall |member: HostID| #[trigger] execution.trace(from).is_member(member) implies
        (exists |i: int| #[trigger] execution.trace(from).is_best_succ(member, i) && i <= 0) by {
        execution.live_first_is_best(live_heads, member);
        execution.best_successor_index_at_most(stable_from, live_heads, from, member, 0);
    };
    assert(at_most_k_until_live_succ(from, 0, execution));
    assert(execution.live_rectify_installations_from(from));
    let fixed_from = execution.bounded_reciprocal_neighbors(window, from, nodes);
    execution.reciprocal_snapshot_is_correct(fixed_from);
    execution.correct_neighbors_stay_fixed(stable_from, from, fixed_from);
    execution.fixed_correct_neighbors_remain_correct(stable_from, fixed_from);
    assert(execution.membership_stable_from(fixed_from));
    let finished = execution.eventually_correct_successor_lists(window, fixed_from);
    assert(execution.ideal_from(finished));
    finished
}

}
