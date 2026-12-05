//! Ideal ring states and the eventual convergence claim.

mod rectification;
mod neighbors;
mod successor_lists;
mod rounds;
mod membership;
mod bounded;
pub(crate) use bounded::repair_round_bound;

use super::{SpecExecution, SpecState, SystemAction};
use crate::{
    hosts::{HostAction, HostState, Message, Packet, R},
    proofs::nat_induction,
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
        forall |member: HostID| #[trigger] self.is_member(member) ==> {
            let host: HostState = self.host_states.index(member);
            let successors = host.successors();
            let first_successor_id: HostID = successors[0];
            successors.len() == R
                && self.has_correct_neighbors(member)
                && (forall |s: HostID| #[trigger] successors.contains(s) ==> self.is_member(s))
                && successors[1..] == self.host_states.index(first_successor_id).successors()[..R - 1]
        }
    }

    pub(crate) proof fn skipped_predecessor_is_not_ideal(self, member: HostID, skipped: HostID)
        requires
            self.is_member(member), self.is_member(skipped),
            between(self.host_states.index(member).predecessor(), skipped, member),
        ensures !self.is_ideal(),
    {
    }

    /// The fixed four-member ring has reciprocal neighbors and complete clockwise lists.
    pub(crate) proof fn four_node_ring_is_ideal(self, a: HostID, b: HostID, c: HostID, d: HostID)
        requires
            a.value < b.value < c.value < d.value,
            forall |id: HostID| #[trigger] self.is_member(id) == (id == a || id == b || id == c || id == d),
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
        broadcast use vstd::seq::group_seq_axioms;
        assert forall |member: HostID| #[trigger] self.is_member(member) implies {
            let successors = self.host_states.index(member).successors();
            successors.len() == R && self.has_correct_neighbors(member)
                && (forall |s: HostID| #[trigger] successors.contains(s) ==> self.is_member(s))
                && successors[1..] == self.host_states.index(successors[0]).successors()[..R - 1]
        } by {
            let host = self.host_states.index(member);
            let successors = host.successors();
            let successor = successors[0];
            let predecessor = host.predecessor();
            assert forall |p: HostID| self.is_member(p) implies
                !(#[trigger] between(member, p, successor)) && !(#[trigger] between(predecessor, p, member)) by {};
            assert forall |s: HostID| successors.contains(s) implies #[trigger] self.is_member(s) by {
                let i = choose |i: int| 0 <= i < successors.len() && successors[i] == s;
                assert(i == 0 || i == 1 || i == 2);
            };
            assert(successors[1..] =~= self.host_states.index(successor).successors()[..R - 1]);
        };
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
    spec fn is_join(self, t: nat) -> bool {
        let before = self.trace(t);
        let after = self.trace(t + 1);
        exists |id: HostID| !before.is_member(id) && #[trigger] after.is_member(id)
    }

    spec fn is_fail(self, t: nat) -> bool {
        let before = self.trace(t);
        let after = self.trace(t + 1);
        exists |id: HostID| #[trigger] before.is_member(id) && !after.is_member(id)
    }

    spec fn membership_stable_from(self, start: nat) -> bool {
        forall |t: nat| start <= t ==> !#[trigger] self.is_join(t) && !self.is_fail(t)
    }

    spec fn ideal_from(self, start: nat) -> bool {
        forall |t: nat| start <= t ==> #[trigger] self.trace(t).is_ideal()
    }

    /// The execution reaches an ideal state and stays ideal thereafter.
    pub closed spec fn eventually_ideal(self) -> bool {
        exists |t: nat| #[trigger] self.ideal_from(t)
    }

    spec fn remains_live_from(self, id: HostID, start: nat) -> bool {
        forall |t: nat| start <= t ==> #[trigger] self.trace(t).is_member(id)
    }

    spec fn dispatches_send(self, dispatch_at: nat, sent_at: nat) -> bool {
        (self.actions)(dispatch_at).dispatches_send(sent_at)
    }

    spec fn starts_stabilization(self, id: HostID, at: nat) -> bool {
        (self.actions)(at).starts_stabilization(id)
    }

    /// Every send whose endpoints stay live from the post-send state onward
    /// is eventually handled or discarded as stale or duplicate.
    spec fn packets_eventually_dispatched(self) -> bool {
        forall |sent_at: nat| {
            match #[trigger] (self.actions)(sent_at).sent_packet() {
                Some(packet) => {
                    let (src, dst) = packet.endpoints();
                    self.remains_live_from(src, sent_at + 1)
                        && self.remains_live_from(dst, sent_at + 1)
                        ==> exists |dispatch_at: nat| sent_at < dispatch_at
                            && #[trigger] self.dispatches_send(dispatch_at, sent_at)
                },
                None => true,
            }
        }
    }

    /// Every host that stays live from some point onward starts stabilization infinitely often.
    spec fn stabilizes_infinitely_often(self) -> bool {
        forall |id: HostID, start: nat| #[trigger] self.remains_live_from(id, start)
            ==> exists |at: nat| start <= at && #[trigger] self.starts_stabilization(id, at)
    }

    /// Fairness assumption needed for convergence: every packet is eventually processed
    /// and every live host stabilizes infinitely often.
    spec fn is_fair(self) -> bool {
        self.packets_eventually_dispatched() && self.stabilizes_infinitely_often()
    }

    spec fn invariant_preservation_assumptions(self) -> bool {
        forall |t: nat| {
            let before = self.trace(t);
            let after = self.trace(t + 1);
            !#[trigger] self.is_join(t) ==> after.next_non_join_with_current_replies(before)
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

    proof fn same_membership_at(self, stable_from: nat, from: nat, to: nat)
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

    proof fn stabilization_at_or_after(self, stable_from: nat, from: nat, id: HostID) -> (at: nat)
        requires
            self.membership_stable_from(stable_from), self.stabilizes_infinitely_often(),
            stable_from <= from, self.trace(from).is_member(id),
        ensures from <= at, self.starts_stabilization(id, at),
    {
        assert(self.remains_live_from(id, from)) by {
            assert forall |t: nat| from <= t implies #[trigger] self.trace(t).is_member(id) by {
                self.same_membership_at(stable_from, from, t);
            }
        }
        choose |at: nat| from <= at && #[trigger] self.starts_stabilization(id, at)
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
            assert(!self.is_join(prev));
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
        self, stable_from: nat, from: nat, id: HostID, bound: nat,
    ) -> (finished: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            self.membership_stable_from(stable_from), self.stabilizes_infinitely_often(),
            stable_from <= from, self.trace(from).is_member(id), bound > 0,
            exists |i: int| #[trigger] self.trace(from).is_best_succ(id, i) && i <= bound,
        ensures
            from <= finished,
            exists |i: int| #[trigger] self.trace(finished).is_best_succ(id, i) && i < bound,
    {
        let start = self.stabilization_at_or_after(stable_from, from, id);
        self.same_membership_at(stable_from, from, start + 1);
        assert(self.trace(start + 1).is_member(id));
        let next_start = self.stabilization_at_or_after(stable_from, start + 1, id);
        self.stabilization_starts_request(id, next_start);
        self.completed_stabilization_improves_bound(stable_from, from, start, next_start, id, bound);
        next_start
    }

    proof fn completed_stabilization_improves_bound(
        self, stable_from: nat, from: nat, start: nat, until: nat, id: HostID, bound: nat,
    )
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            self.membership_stable_from(stable_from),
            stable_from <= from <= start < until, self.trace(from).is_member(id), bound > 0,
            self.starts_stabilization(id, start),
            self.trace(until).host_states.index(id).pending_successor_request().is_none(),
            exists |i: int| #[trigger] self.trace(from).is_best_succ(id, i) && i <= bound,
        ensures
            exists |i: int| #[trigger] self.trace(until).is_best_succ(id, i) && i < bound,
    {
        broadcast use vstd::map::group_map_lemmas;
        broadcast use vstd::seq::group_seq_axioms;

        self.stabilization_starts_request(id, start);
        let initial_host = self.trace(start).host_states.index(id);
        let query = (initial_host.successors()[0], initial_host.request_counter());
        assert(start + 1 < until);
        let finish = self.pending_request_completion(
            id, |host: HostState| host.pending_successor_request() == Some(query), start + 1, until,
        );
        let before = self.trace(finish);
        let after = self.trace(finish + 1);
        self.same_membership_at(stable_from, from, finish);
        self.same_membership_at(stable_from, from, finish + 1);
        assert(before.is_member(id) && after.is_member(id));

        assert(self.valid_step_at(finish));
        let (action, sent) = match (self.actions)(finish) {
            SystemAction::Host { id: acting, action, sent, .. } => {
                assert(acting == id);
                (action, sent)
            },
            _ => {
                assert(false);
                return;
            },
        };
        let old_host = before.host_states.index(id);
        let new_host = after.host_states.index(id);
        new_host.completed_successor_request_effect(&old_host, before.host_states, action, sent, query.0, query.1);
        let witness = if action is Timeout {
            let initial_index = choose |i: int| #[trigger] self.trace(from).is_best_succ(id, i) && i <= bound;
            let index = self.best_successor_index_at_most(stable_from, from, finish, id, initial_index);
            assert(index > 0);
            assert(new_host.successors()[index - 1] == old_host.successors()[index]);
            assert(after.is_member(new_host.successors()[index - 1]));
            index - 1
        } else {
            let reply = action.received_packet().unwrap();
            let reply_at = self.query_reply_origin(start, finish, id, query.0, query.1, reply);
            self.same_membership_at(stable_from, reply_at, finish + 1);
            0
        };
        let index = after.first_live_successor_at_or_before(id, witness);
        assert(index < bound);
        self.best_successor_index_at_most(stable_from, finish + 1, until, id, index);
    }

    // If initially every host has at most `bound` dead hosts until the first live host
    // on their successor list, eventually every host will have at most `bound - 1` dead hosts
    // until the first live host on their successor list.
    proof fn stabilization_round_finishes(
        self, stable_from: nat, from: nat, bound: nat, members: Set<HostID>,
    ) -> (finished: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            self.membership_stable_from(stable_from), self.stabilizes_infinitely_often(),
            stable_from <= from, bound > 0, at_most_k_until_live_succ(from, bound, self),
            forall |id: HostID| #[trigger] members.contains(id) ==> self.trace(from).is_member(id),
        ensures
            from <= finished,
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
            let member_finished = self.stabilization_improves_bound(stable_from, from, member, bound);
            let others = members.remove(member);
            let others_finished = self.stabilization_round_finishes(stable_from, from, bound, others);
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
                self.same_membership_at(stable_from, from, earlier);
                assert(self.trace(earlier).is_member(id));
                self.best_successor_index_at_most(stable_from, earlier, finished, id, i);
            }
            finished
        }
    }

    // Carry the invariant and the initialization/registration guarantee on host keys.
    proof fn invariant_holds_at(self, t: nat)
        requires
            self.is_valid(),
            self.invariant_preservation_assumptions(),
        ensures
            self.trace(t).invariant(),
            self.trace(t).live_hosts_well_formed(),
            forall |id: HostID| #[trigger] self.trace(t).host_states.contains_key(id) ==> id.well_formed(),
        decreases t,
    {
        if t == 0 {
            self.trace(0).init_establishes_invariant();
            assert forall |id: HostID| #[trigger] self.trace(0).host_states.contains_key(id)
                implies id.well_formed() by {
                self.trace(0).host_states.index(id).valid_id_and_successors();
            };
        } else {
            let prev = (t - 1) as nat;
            self.invariant_holds_at(prev);
            assert(self.valid_step_at(prev));
            let before = self.trace(prev);
            let after = self.trace(t);
            let label = (self.actions)(prev);
            broadcast use vstd::map::group_map_lemmas;
            assert forall |id: HostID| #[trigger] after.host_states.contains_key(id)
                implies id.well_formed() by {
                if !before.host_states.contains_key(id) {
                    assert(label == SystemAction::Register { id });
                    after.host_states.index(id).registration_is_inactive();
                    after.host_states.index(id).valid_id_and_successors();
                }
            };
            if self.is_join(prev) {
                let joined = choose |id: HostID| !before.is_member(id) && #[trigger] after.is_member(id);
                match label {
                    SystemAction::Host { id, action, sent, .. } => {
                        assert(joined == id);
                        assert(after.host_states.index(id).step_with_action(
                            &before.host_states.index(id), before.host_states, action, sent,
                        ));
                        match action {
                            HostAction::Join { .. } => {},
                            _ => assert(false),
                        }
                    },
                    SystemAction::Register { id } => {
                        assert(joined == id);
                        after.host_states.index(id).registration_is_inactive();
                    },
                    SystemAction::Stutter => assert(false),
                }
                assert(label matches SystemAction::Host { action: HostAction::Join { .. }, .. });
                after.join_preserves_invariant(before, label);
            } else {
                self.trace(t).non_join_step_preserves_invariant(self.trace(prev));
            }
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

/// First step in stabilization proof: eventually every host has a live first entry on its successor list.
proof fn eventually_live_first_successors(execution: SpecExecution, stable_from: nat)
    requires
        execution.is_valid(),
        execution.stabilizes_infinitely_often(),
        execution.membership_stable_from(stable_from),
        execution.invariant_preservation_assumptions(),
    ensures
        exists |t: nat| t >= stable_from && at_most_k_until_live_succ(t, 0, execution),
{
    // Strategy: we prove by induction that for every 0 <= b <= R - 1, there exists
    // a time t >= stable_from such that at time t, there are at most b dead hosts
    // before the first live host on each successor list.
    let exists_time_t_at_most_k_until_live_succ = |n: nat| -> bool {
        n <= R - 1 ==> exists |t: nat, k: nat| t >= stable_from
            && k == R - 1 - n && #[trigger] at_most_k_until_live_succ(t, k, execution)
    };

    // The base case is b = R - 1. This one follows because every successor length has
    // length R, and by assumption/invariant every successor list has at least one live entry.
    assert(exists_time_t_at_most_k_until_live_succ(0)) by {
        execution.invariant_holds_at(stable_from);
        let state = execution.trace(stable_from);
        state.well_formed_hosts_have_fixed_successor_lengths();
        let bound = (R - 1) as nat;
        assert forall |h: HostID| #[trigger] state.is_member(h) implies
            (exists |j: int| #[trigger] state.is_best_succ(h, j) && j <= bound) by {
            let index = state.best_successor_is_live(h);
            assert(index <= bound);
        }
        assert(at_most_k_until_live_succ(stable_from, bound, execution));
    };

    // For the inductive case:
    assert forall |k: nat| exists_time_t_at_most_k_until_live_succ(k) implies #[trigger] exists_time_t_at_most_k_until_live_succ(k + 1) by {
        broadcast use vstd::set::lemma_set_filter;

        if k < R - 1 {
            let (from, bound) = choose |t: nat, b: nat| t >= stable_from
                && b == R - 1 - k && #[trigger] at_most_k_until_live_succ(t, b, execution);
            let state = execution.trace(from);
            let members = state.host_states.dom().filter(|id: HostID| state.is_member(id));

            // Most of the work is in this lemma, the rest is boilerplate
            let finished = execution.stabilization_round_finishes(stable_from, from, bound, members);

            let tighter = (bound - 1) as nat;
            execution.same_membership_at(stable_from, from, finished);
            assert forall |id: HostID| #[trigger] execution.trace(finished).is_member(id) implies
                (exists |i: int| #[trigger] execution.trace(finished).is_best_succ(id, i) && i <= tighter) by {
                assert(members.contains(id));
                let i = choose |i: int| #[trigger] execution.trace(finished).is_best_succ(id, i) && i < bound;
                assert(i <= tighter);
            }
            assert(at_most_k_until_live_succ(finished, tighter, execution));
        }
    }

    // Appeal to induction and we are done
    nat_induction((R - 1) as nat, exists_time_t_at_most_k_until_live_succ);
    let (t, bound) = choose |t: nat, b: nat| t >= stable_from && b == 0
        && #[trigger] at_most_k_until_live_succ(t, b, execution);
    assert(at_most_k_until_live_succ(t, 0, execution));
}

/// Second phase: every live member eventually has correct successor and predecessor pointers.
proof fn eventually_correct_neighbors(
    execution: SpecExecution, stable_from: nat, from: nat,
) -> (finished: nat)
requires
    execution.is_valid(),
    execution.is_fair(),
    execution.membership_stable_from(stable_from),
    execution.invariant_preservation_assumptions(),
    stable_from <= from,
    at_most_k_until_live_succ(from, 0, execution),
    execution.live_rectify_installations_from(from),
ensures
    from <= finished,
    execution.neighbors_fixed_from(finished),
    at_most_k_until_live_succ(finished, 0, execution),
    forall |t: nat, member: HostID| finished <= t && #[trigger] execution.trace(t).is_member(member)
        ==> execution.trace(t).has_correct_neighbors(member),
{
    // Choose a suffix where the maintenance steps have stopped changing neighbor pointers.
    assert(execution.neighbor_repair_from(stable_from, from));
    let finished = execution.neighbors_stop_changing(stable_from, from);

    // A stabilization and its notification force the fixed pointers to agree on each edge.
    execution.fixed_neighbors_are_reciprocal(stable_from, finished);

    // Reciprocal edges exclude appendages. The existing ring invariant then supplies ordering.
    execution.reciprocal_snapshot_is_correct(finished);

    // Carry correctness along the suffix using the fixed membership and pointers.
    execution.fixed_correct_neighbors_remain_correct(stable_from, finished);
    finished
}

/// A valid, fair execution with stable membership eventually stays ideal.
proof fn protocol_convergence(execution: SpecExecution, stable_from: nat)
    requires
        execution.is_valid(),
        execution.is_fair(),
        execution.membership_stable_from(stable_from),
        execution.invariant_preservation_assumptions(),
    ensures execution.eventually_ideal(),
{
    eventually_live_first_successors(execution, stable_from);
    let live_heads = choose |t: nat| stable_from <= t && at_most_k_until_live_succ(t, 0, execution);
    let live_predecessors = execution.eventually_rectify_installs_live_predecessors(stable_from);
    let from = if live_heads < live_predecessors { live_predecessors } else { live_heads };

    execution.same_membership_at(stable_from, live_heads, from);
    assert forall |member: HostID| #[trigger] execution.trace(from).is_member(member) implies
        (exists |i: int| #[trigger] execution.trace(from).is_best_succ(member, i) && i <= 0) by {
        execution.live_first_is_best(live_heads, member);
        execution.best_successor_index_at_most(stable_from, live_heads, from, member, 0);
    };
    assert(at_most_k_until_live_succ(from, 0, execution));
    assert(execution.live_rectify_installations_from(from));
    let fixed_from = eventually_correct_neighbors(execution, stable_from, from);
    assert(execution.membership_stable_from(fixed_from));
    let finished = execution.eventually_correct_successor_lists(fixed_from);
    assert(execution.ideal_from(finished));
}

}
