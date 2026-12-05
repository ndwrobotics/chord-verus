//! Convergence of first successors and predecessors after membership stabilizes.

use super::{at_most_k_until_live_succ, SpecExecution, SpecState, SystemAction};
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

    spec fn successor_error(self, member: HostID) -> int {
        let successor = self.neighbors(member).0;
        if successor == member { full_turn() } else { clockwise_rank(member, successor) }
    }

    spec fn predecessor_error(self, member: HostID) -> int {
        let predecessor = self.neighbors(member).1;
        if !self.is_member(predecessor) {
            full_turn() + 1
        } else if predecessor == member {
            full_turn()
        } else {
            full_turn() - clockwise_rank(member, predecessor)
        }
    }

    spec fn neighbor_error(self, member: HostID) -> nat {
        (self.successor_error(member) + self.predecessor_error(member)) as nat
    }

    proof fn neighbor_error_comparison(self, before: Self, member: HostID)
        requires
            ({
                let (old_successor, old_predecessor) = before.neighbors(member);
                let (successor, predecessor) = self.neighbors(member);
                (successor != old_successor ==> between(member, successor, old_successor))
                    && (if predecessor == old_predecessor {
                        self.is_member(predecessor) == before.is_member(predecessor)
                    } else {
                        self.is_member(predecessor)
                            && (!before.is_member(old_predecessor) || between(old_predecessor, predecessor, member))
                    })
            }),
        ensures
            self.neighbor_error(member) <= before.neighbor_error(member),
            self.neighbors(member) != before.neighbors(member)
                ==> self.neighbor_error(member) < before.neighbor_error(member),
    {
        let (old_successor, old_predecessor) = before.neighbors(member);
        let (successor, predecessor) = self.neighbors(member);
        if successor != old_successor {
            clockwise_order(member, member, successor, old_successor);
            assert(self.successor_error(member) < before.successor_error(member));
        }
        if predecessor != old_predecessor {
            if before.is_member(old_predecessor) {
                clockwise_order(member, old_predecessor, predecessor, member);
            }
            assert(self.predecessor_error(member) < before.predecessor_error(member));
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

    pub(super) proof fn first_successor_stays_live(self, stable_from: nat, from: nat, at: nat, member: HostID)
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
        self.neighbor_step_effect(stable_from, from, at, member);
        self.trace(at + 1).neighbor_error_comparison(self.trace(at), member);
    }

    pub(super) proof fn neighbor_step_effect(self, stable_from: nat, from: nat, at: nat, member: HostID)
        requires
            self.neighbor_repair_from(stable_from, from), from <= at,
            self.trace(from).is_member(member),
        ensures
            ({
                let before = self.trace(at);
                let after = self.trace(at + 1);
                let (old_successor, old_predecessor) = before.neighbors(member);
                let (successor, predecessor) = after.neighbors(member);
                (successor != old_successor ==> between(member, successor, old_successor))
                    && (if predecessor == old_predecessor {
                        after.is_member(predecessor) == before.is_member(predecessor)
                    } else {
                        after.is_member(predecessor)
                            && (!before.is_member(old_predecessor) || between(old_predecessor, predecessor, member))
                    })
            }),
    {
        hide(at_most_k_until_live_succ);
        hide(SpecState::is_best_succ);
        hide(SpecState::one_live_successor);

        let before = self.trace(at);
        let after = self.trace(at + 1);
        self.same_membership_at(stable_from, at, at + 1);
        let (old_successor, old_predecessor) = before.neighbors(member);
        let (new_successor, new_predecessor) = after.neighbors(member);
        assert(before.is_member(old_predecessor) == after.is_member(old_predecessor));
        if before.neighbors(member) == after.neighbors(member) {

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
        }
        if old_predecessor != new_predecessor {
            new.live_step_predecessor_effect(&old, before.host_states, action, sent);
            assert(self.rectify_installation_at(at) == Some(new_predecessor));
            assert(self.rectify_installation_at(at).is_some());
            assert(after.is_member(new_predecessor));
        }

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

    proof fn member_neighbors_stop_changing(self, stable_from: nat, from: nat, start: nat, member: HostID)
        -> (finished: nat)
        requires
            self.neighbor_repair_from(stable_from, from), from <= start,
            self.trace(from).is_member(member),
        ensures start <= finished, self.neighbors_fixed_for(member, finished),
        decreases self.trace(start).neighbor_error(member),
    {
        // Recurse only upon finding a later change, which strictly lowers this member's error.
        if exists |later: nat| start <= later
            && #[trigger] self.trace(later).neighbors(member) != self.trace(start).neighbors(member)
        {
            let later = choose |later: nat| start <= later
                && #[trigger] self.trace(later).neighbors(member) != self.trace(start).neighbors(member);
            self.neighbor_error_over_time(stable_from, from, start, later, member);
            self.member_neighbors_stop_changing(stable_from, from, later, member)
        } else {
            start
        }
    }

    proof fn neighbors_stop_changing_for(self, stable_from: nat, from: nat, members: Set<HostID>)
        -> (finished: nat)
        requires
            self.neighbor_repair_from(stable_from, from),
            forall |member: HostID| #[trigger] members.contains(member) ==> self.trace(from).is_member(member),
        ensures from <= finished,
            forall |member: HostID| #[trigger] members.contains(member) ==> self.neighbors_fixed_for(member, finished),
        decreases members.len(),
    {
        broadcast use vstd::set::group_set_lemmas;

        if members.len() == 0 {
            from
        } else {
            vstd::set::lemma_set_choose_len(members);
            let member = members.choose();
            let member_finished = self.member_neighbors_stop_changing(stable_from, from, from, member);
            let others = members.remove(member);
            let others_finished = self.neighbors_stop_changing_for(stable_from, from, others);
            let finished = if member_finished < others_finished { others_finished } else { member_finished };
            assert forall |id: HostID| #[trigger] members.contains(id)
                implies self.neighbors_fixed_for(id, finished) by {
                let earlier = if id == member { member_finished } else { others_finished };
                assert(self.neighbors_fixed_for(id, earlier));
                assert forall |t: nat| finished <= t implies
                    #[trigger] self.trace(t).neighbors(id) == self.trace(finished).neighbors(id) by {
                    assert(self.trace(t).neighbors(id) == self.trace(earlier).neighbors(id));
                };
            };
            finished
        }
    }

    pub(super) proof fn neighbors_stop_changing(self, stable_from: nat, from: nat) -> (finished: nat)
        requires self.neighbor_repair_from(stable_from, from),
        ensures
            from <= finished, self.neighbors_fixed_from(finished), at_most_k_until_live_succ(finished, 0, self),
    {
        broadcast use vstd::set::lemma_set_filter;

        let before = self.trace(from);
        let members = before.host_states.dom().filter(|id: HostID| before.is_member(id));
        let finished = self.neighbors_stop_changing_for(stable_from, from, members);
        self.same_membership_at(stable_from, from, finished);
        assert forall |id: HostID| #[trigger] self.trace(finished).is_member(id) implies
            self.neighbors_fixed_for(id, finished) && self.trace(finished).is_best_succ(id, 0) by {
            assert(members.contains(id));
            let index = choose |i: int| #[trigger] before.is_best_succ(id, i) && i <= 0;
            assert(index == 0);
            self.best_successor_index_at_most(stable_from, from, finished, id, 0);
        };
        assert(at_most_k_until_live_succ(finished, 0, self));
        finished
    }

    pub(super) proof fn all_intervals_fixed_implies_neighbors_fixed(self, from: nat)
        requires forall |end: nat| from <= end ==> #[trigger] self.neighbors_fixed_through(from, end),
        ensures self.neighbors_fixed_from(from),
    {
        assert forall |id: HostID| #[trigger] self.trace(from).is_member(id)
            implies self.neighbors_fixed_for(id, from) by {
            assert forall |end: nat| from <= end implies
                #[trigger] self.trace(end).neighbors(id) == self.trace(from).neighbors(id) by {
                assert(self.neighbors_fixed_through(from, end));
            };
        };
    }

    proof fn fixed_neighbors_through(self, from: nat, end: nat)
        requires self.neighbors_fixed_from(from), from <= end,
        ensures self.neighbors_fixed_through(from, end),
    {
        assert forall |t: nat, id: HostID| from <= t <= end && self.trace(from).is_member(id)
            implies #[trigger] self.trace(t).neighbors(id) == self.trace(from).neighbors(id) by {
            self.fixed_neighbors_at(from, t, id);
        };
    }

    pub(super) proof fn fixed_neighbors_at(self, from: nat, at: nat, member: HostID)
        requires
            self.neighbors_fixed_from(from), from <= at, self.trace(from).is_member(member),
        ensures self.trace(at).neighbors(member) == self.trace(from).neighbors(member),
    {
        assert(self.neighbors_fixed_for(member, from));
    }

    proof fn remains_live_in_stable_suffix(self, stable_from: nat, at: nat, member: HostID)
        requires
            self.membership_stable_from(stable_from), stable_from <= at, self.trace(at).is_member(member),
        ensures self.remains_live_from(member, at),
    {
        assert forall |t: nat| at <= t implies #[trigger] self.trace(t).is_member(member) by {
            self.same_membership_at(stable_from, at, t);
        };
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
    proof fn fixed_edge_notifies(self, stable_from: nat, fixed_from: nat, member: HostID) -> (notified: nat)
        requires
            self.is_valid(), self.is_fair(), self.membership_stable_from(stable_from),
            stable_from <= fixed_from, self.neighbors_fixed_from(fixed_from),
            self.trace(fixed_from).is_member(member), self.trace(fixed_from).is_best_succ(member, 0),
        ensures
            fixed_from <= notified,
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
        let start = self.stabilization_at_or_after(stable_from, fixed_from, member);
        self.same_membership_at(stable_from, fixed_from, start + 1);
        let next_start = self.stabilization_at_or_after(stable_from, start + 1, member);
        self.stabilization_starts_request(member, next_start);
        self.fixed_neighbors_through(fixed_from, next_start);
        self.fixed_edge_notifies_in(stable_from, fixed_from, start, next_start, member)
    }

    pub(super) open spec fn neighbors_fixed_through(self, from: nat, end: nat) -> bool {
        forall |t: nat, id: HostID| from <= t <= end && self.trace(from).is_member(id)
            ==> #[trigger] self.trace(t).neighbors(id) == self.trace(from).neighbors(id)
    }

    proof fn fixed_edge_notifies_in(
        self, stable_from: nat, fixed_from: nat, start: nat, until: nat, member: HostID,
    ) -> (notified: nat)
        requires
            self.is_valid(), self.membership_stable_from(stable_from),
            stable_from <= fixed_from <= start < until, self.neighbors_fixed_through(fixed_from, until),
            self.trace(fixed_from).is_member(member), self.trace(fixed_from).is_best_succ(member, 0),
            self.starts_stabilization(member, start),
            self.trace(until).host_states.index(member).pending_successor_request().is_none(),
            self.trace(until).host_states.index(member).pending_predecessor_request().is_none(),
        ensures
            fixed_from <= start <= notified < until,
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
        self.same_membership_at(stable_from, fixed_from, start);
        assert(self.trace(start).is_member(member));
        self.stabilization_starts_request(member, start);
        assert(self.trace(start).neighbors(member) == fixed.neighbors(member));
        let request_id = self.trace(start).host_states.index(member).request_counter();
        assert(start + 1 < until) by {
            if start + 1 == until {
                assert(self.trace(until).host_states.index(member).pending_successor_request()
                    == Some((successor, request_id)));
            }
        };
        // The next start witnesses completion of both queries from this stabilization.
        let pending = |host: HostState| host.pending_successor_request() == Some((successor, request_id));
        let finish = self.pending_request_completion(member, pending, start + 1, until);
        self.same_membership_at(stable_from, fixed_from, finish);
        self.same_membership_at(stable_from, fixed_from, finish + 1);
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
        assert(self.trace(reply_at).neighbors(successor) == fixed.neighbors(successor));
        assert(reply.message() matches Message::StabilizeFromSuccessorReply { prdc, .. } && prdc == predecessor);
        new.successor_reply_continues_stabilization(&before.index(member), before, reply, sent);
        if !between(member, predecessor, successor) {
            assert(sent.is_some() && sent.unwrap().endpoints() == (member, successor));
            finish
        } else {
            let pending = |host: HostState| host.pending_predecessor_request() == Some(predecessor);
            assert(new.pending_predecessor_request() == Some(predecessor));
            assert(self.trace(until).host_states.index(member).pending_predecessor_request().is_none());
            assert(finish + 1 < until);
            let probe = self.pending_request_completion(member, pending, finish + 1, until);
            self.same_membership_at(stable_from, fixed_from, probe);
            self.same_membership_at(stable_from, fixed_from, probe + 1);
            assert(self.trace(probe).is_member(member) && self.trace(probe + 1).is_member(member));
            let (action, sent) = self.request_completion_action(member, probe, pending);
            let before = self.trace(probe).host_states;
            self.trace(probe + 1).host_states.index(member).completed_predecessor_request_effect(
                &before.index(member), before, action, sent, predecessor,
            );
            assert(self.trace(probe).neighbors(member) == fixed.neighbors(member));
            assert(self.trace(probe + 1).neighbors(member) == fixed.neighbors(member));
            assert(predecessor != successor);
            assert(action is Timeout);
            assert(!self.trace(probe).is_member(predecessor));
            assert(!fixed.is_member(predecessor));
            assert(sent.is_some() && sent.unwrap().endpoints() == (member, successor));
            probe
        }
    }

    proof fn fixed_edge_is_reciprocal(self, stable_from: nat, fixed_from: nat, member: HostID)
        requires
            self.is_valid(), self.is_fair(), self.membership_stable_from(stable_from),
            stable_from <= fixed_from, self.neighbors_fixed_from(fixed_from),
            self.trace(fixed_from).is_member(member), self.trace(fixed_from).is_best_succ(member, 0),
            self.trace(fixed_from).neighbors(member).0 != member,
        ensures self.trace(fixed_from).neighbors(self.trace(fixed_from).neighbors(member).0).1 == member,
    {
        let fixed = self.trace(fixed_from);
        let successor = fixed.neighbors(member).0;
        let predecessor = fixed.neighbors(successor).1;
        let notified = self.fixed_edge_notifies(stable_from, fixed_from, member);
        let packet = (self.actions)(notified).sent_packet().unwrap();
        self.same_membership_at(stable_from, fixed_from, notified + 1);
        self.remains_live_in_stable_suffix(stable_from, notified + 1, member);
        self.remains_live_in_stable_suffix(stable_from, notified + 1, successor);
        let handled = self.fair_rectify_send_is_handled(notified, packet);
        self.same_membership_at(stable_from, fixed_from, handled + 1);
        let next_start = self.stabilization_at_or_after(stable_from, handled + 1, successor);
        self.stabilization_starts_request(successor, next_start);
        self.fixed_neighbors_through(fixed_from, next_start);
        self.completed_rectification_is_reciprocal(stable_from, fixed_from, notified, handled, next_start, member);
    }

    proof fn completed_rectification_is_reciprocal(
        self, stable_from: nat, fixed_from: nat, notified: nat, handled: nat, until: nat, member: HostID,
    )
        requires
            self.is_valid(), self.membership_stable_from(stable_from),
            stable_from <= fixed_from <= notified < handled < until,
            self.neighbors_fixed_through(fixed_from, until),
            ({
                let fixed = self.trace(fixed_from);
                let successor = fixed.neighbors(member).0;
                let predecessor = fixed.neighbors(successor).1;
                fixed.is_member(member) && fixed.is_member(successor) && successor != member
                    && (!fixed.is_member(predecessor) || !between(member, predecessor, successor))
                    && self.trace(until).host_states.index(successor).pending_rectify_request().is_none()
                    && ((self.actions)(handled) matches SystemAction::Host {
                            id, action: HostAction::HandlePacket { packet }, received_from: Some(origin), ..
                        } && id == successor && origin == notified && packet.rectify_trigger().is_some()
                            && packet.endpoints() == (member, successor))
            }),
        ensures self.trace(fixed_from).neighbors(self.trace(fixed_from).neighbors(member).0).1 == member,
    {
        let fixed = self.trace(fixed_from);
        let successor = fixed.neighbors(member).0;
        let predecessor = fixed.neighbors(successor).1;
        assert(self.trace(handled).neighbors(successor) == fixed.neighbors(successor));
        assert(self.valid_step_at(handled));
        let packet = (self.actions)(handled).sent_packet();
        let received = if let SystemAction::Host { action: HostAction::HandlePacket { packet }, .. } = (self.actions)(handled) {
            packet
        } else { arbitrary() };
        let before = self.trace(handled).host_states;
        self.trace(handled + 1).host_states.index(successor).handled_rectify_trigger_effect(
            &before.index(successor), before, received, packet,
        );
        let request_id = before.index(successor).request_counter();
        let request = (predecessor, request_id, member);
        assert(handled + 1 < until);
        let pending = |host: HostState| host.pending_rectify_request() == Some(request);
        assert(!pending(self.trace(until).host_states.index(successor)));
        let finish = self.pending_request_completion(successor, pending, handled + 1, until);
        self.same_membership_at(stable_from, fixed_from, finish);
        self.same_membership_at(stable_from, fixed_from, finish + 1);
        assert(self.trace(finish).is_member(successor) && self.trace(finish + 1).is_member(successor));
        let (action, sent) = self.request_completion_action(successor, finish, pending);
        let before = self.trace(finish).host_states;
        self.trace(finish + 1).host_states.index(successor).completed_rectify_request_effect(
            &before.index(successor), before, action, sent, request,
        );
        assert(self.trace(finish + 1).neighbors(successor) == fixed.neighbors(successor));
        if !(action is Timeout) && predecessor != member {
            let reply = action.received_packet().unwrap();
            let reply_at = self.query_reply_origin(handled, finish, successor, predecessor, request_id, reply);
            self.same_membership_at(stable_from, fixed_from, reply_at);
            assert(fixed.is_member(predecessor));
            assert(!between(member, predecessor, successor));
            assert(between(predecessor, member, successor));
        }
        assert(self.trace(finish + 1).host_states.index(successor).predecessor() == member
            || predecessor == member);
    }

    pub(super) proof fn quiet_round_is_reciprocal(
        self, stable_from: nat, from: nat, until: nat, member: HostID, start: nat,
    )
        requires
            self.is_valid(), self.membership_stable_from(stable_from),
            stable_from <= from <= start < until, self.neighbors_fixed_through(from, until),
            self.trace(from).is_member(member), self.trace(from).is_best_succ(member, 0),
            self.trace(from).neighbors(member).0 != member,
            self.starts_stabilization(member, start),
            self.trace(until).members_idle(),
            forall |edge: nat| from <= edge < until
                && (#[trigger] (self.actions)(edge).sent_packet() matches Some(packet)
                    && self.trace(edge + 1).is_member(packet.dst))
                ==> edge + 1 < until && self.dispatches_send(edge + 1, edge),
        ensures self.trace(from).neighbors(self.trace(from).neighbors(member).0).1 == member,
    {
        let fixed = self.trace(from);
        let successor = fixed.neighbors(member).0;
        self.same_membership_at(stable_from, from, until);
        self.same_membership_at(stable_from, from, start);
        assert(self.trace(until).is_member(member) && self.trace(until).is_member(successor));
        self.trace(until).host_states.index(member).idle_has_no_pending_queries();
        self.trace(until).host_states.index(successor).idle_has_no_pending_queries();
        let notified = self.fixed_edge_notifies_in(stable_from, from, start, until, member);
        let packet = (self.actions)(notified).sent_packet().unwrap();
        self.same_membership_at(stable_from, from, notified + 1);
        let handled = self.rectify_dispatch_was_handled(notified, notified + 1, packet);
        self.completed_rectification_is_reciprocal(stable_from, from, notified, handled, until, member);
    }

    pub(super) proof fn fixed_neighbors_are_reciprocal(self, stable_from: nat, from: nat)
        requires
            self.is_valid(), self.is_fair(), self.membership_stable_from(stable_from),
            self.invariant_preservation_assumptions(), stable_from <= from,
            self.neighbors_fixed_from(from), at_most_k_until_live_succ(from, 0, self),
        ensures self.trace(from).reciprocal_best_successors(),
    {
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
            self.fixed_edge_is_reciprocal(stable_from, from, member);
        };
    }
}

}
