//! Bounded traces of executable maintenance.

use super::{SpecState, SystemAction};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::{hosts::HostAction, ring::HostID};

verus! {

pub(crate) ghost struct FiniteExecution {
    pub states: Seq<SpecState>,
    pub actions: Seq<SystemAction>,
}

impl FiniteExecution {
    pub(crate) open spec fn stable_between(self, start: nat, end: nat) -> bool {
        forall |t: int| start <= t <= end ==>
            #[trigger] self.states[t].same_membership(self.states[start as int])
    }

    pub(crate) open spec fn drains_live_sends(self, start: nat, end: nat) -> bool {
        forall |edge: int| start <= edge < end
            && (#[trigger] self.actions[edge].sent_packet() matches Some(packet)
                && self.states[edge + 1].is_member(packet.dst))
            ==> edge + 1 < end && self.actions[edge + 1].dispatches_send(edge as nat)
    }

    /// A drained exchange consumes only its own sends, on the next edge.
    pub(crate) open spec fn serial_dispatches(self, start: nat, end: nat) -> bool {
        forall |edge: int| start <= edge < end ==> match #[trigger] self.actions[edge].received_origin() {
            Some(origin) => start <= origin && origin + 1 == edge,
            None => true,
        }
    }

    /// Each send to a recipient live in its post-state has a next-edge dispatch.
    pub(crate) open spec fn serves_live_sends(self, start: nat, end: nat) -> bool {
        forall |edge: int| start <= edge < end
            && (#[trigger] self.actions[edge].sent_packet() matches Some(packet)
                && self.states[edge + 1].is_member(packet.dst))
            ==> edge + 1 < self.actions.len() && self.actions[edge + 1].dispatches_send(edge as nat)
    }

    pub(crate) open spec fn starts_members_in(self, start: nat, end: nat) -> bool {
        forall |id: HostID| #[trigger] self.states[start as int].is_member(id) ==>
            exists |edge: int| start <= edge < end && #[trigger] self.actions[edge].starts_stabilization(id)
    }

    pub(crate) open spec fn valid_edge(self, edge: nat) -> bool {
        let before = self.states[edge as int];
        let after = self.states[(edge + 1) as int];
        let action = self.actions[edge as int];
        after.next_with_action(before, action)
            && action.has_valid_origin(edge, |t: nat| self.actions[t as int])
            && (action matches SystemAction::Host { action: HostAction::Join { .. }, .. }
                || after.next_non_join_with_current_replies(before))
    }

    pub(crate) open spec fn is_valid(self) -> bool {
        self.states.len() == self.actions.len() + 1 && self.states[0].init()
            && (forall |edge: nat| edge < self.actions.len() ==> #[trigger] self.valid_edge(edge))
    }

    pub(crate) open spec fn membership_is_stable(self) -> bool {
        forall |t: int| 0 <= t < self.states.len() ==>
            #[trigger] self.states[t].same_membership(self.states[0])
    }

    pub(crate) open spec fn all_sends_dispatched(self) -> bool {
        forall |sent: int| 0 <= sent < self.actions.len()
            && #[trigger] self.actions[sent].sent_packet().is_some() ==>
            exists |at: int| sent < at < self.actions.len()
                && #[trigger] self.actions[at].dispatches_send(sent as nat)
    }

    pub(crate) open spec fn every_member_starts_each_round(self, rounds: nat, round_size: nat) -> bool {
        forall |round: nat, id: HostID|
            round < rounds && self.states[0].is_member(id) ==>
            #[trigger] self.starts_in_round(id, round, round_size)
    }

    pub(crate) open spec fn starts_in_round(self, id: HostID, round: nat, round_size: nat) -> bool {
        exists |at: int| round * round_size <= at < (round + 1) * round_size
            && at < self.actions.len() && #[trigger] self.actions[at].starts_stabilization(id)
    }

    pub(crate) proof fn append_transition(self, after: SpecState, action: SystemAction) -> (trace: Self)
        requires
            self.is_valid(),
            after.next_with_action(self.states.last(), action),
            !(action matches SystemAction::Host { action: HostAction::Join { .. }, .. })
                ==> after.next_non_join_with_current_replies(self.states.last()),
            action.has_valid_origin(self.actions.len(), |t: nat| self.actions[t as int]),
        ensures
            trace.is_valid(),
            trace.states == self.states.push(after), trace.actions == self.actions.push(action),
    {
        broadcast use vstd::seq::group_seq_axioms;
        let trace = Self { states: self.states.push(after), actions: self.actions.push(action) };
        assert forall |edge: nat| edge < trace.actions.len() implies
            #[trigger] trace.valid_edge(edge) by {
            if edge < self.actions.len() {
                assert(self.valid_edge(edge));
            }
            let label = trace.actions[edge as int];
            if let SystemAction::Host { received_from: Some(origin), .. } = label {
                assert(self.actions[origin as int] == trace.actions[origin as int]);
            }
        };
        trace
    }

    pub(crate) proof fn append(self, after: SpecState, action: SystemAction) -> (trace: Self)
        requires
            self.is_valid(),
            self.membership_is_stable(),
            after.next_with_action(self.states.last(), action),
            after.next_non_join_with_current_replies(self.states.last()),
            after.same_membership(self.states.last()),
            action.has_valid_origin(self.actions.len(), |t: nat| self.actions[t as int]),
        ensures
            trace.is_valid(), trace.membership_is_stable(),
            trace.states == self.states.push(after), trace.actions == self.actions.push(action),
    {
        broadcast use vstd::seq::group_seq_axioms;
        let trace = self.append_transition(after, action);
        assert forall |t: int| 0 <= t < trace.states.len() implies
            #[trigger] trace.states[t].same_membership(trace.states[0]) by {
            if t == self.states.len() {
                assert(self.states.last() == self.states[self.states.len() - 1]);
                assert(self.states.last().same_membership(self.states[0]));
                assert forall |id: HostID| #[trigger] after.is_member(id) == self.states[0].is_member(id) by {
                    assert(after.is_member(id) == self.states.last().is_member(id));
                };
            } else {
                assert(self.states[t].same_membership(self.states[0]));
            }
        };
        trace
    }
}

} // verus!
