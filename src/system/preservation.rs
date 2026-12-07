use super::{SpecExecution, SpecState, SystemAction};
use crate::{
    hosts::{Packet, R},
    ring::{between, clockwise_order, consecutive_positions_skip_none, HostID},
};
use vstd::{prelude::*, set_lib::lemma_len_subset};

verus! {

impl SpecState {
    /// Zave's invariant and the six safety properties it implies.
    pub(crate) open spec fn has_ring_safety(self) -> bool {
        &&& self.invariant()
        &&& self.no_duplicates()
        &&& self.ordered_successor_lists()
        &&& self.at_least_one_ring()
        &&& self.at_most_one_ring()
        &&& self.ordered_ring()
        &&& self.connected_appendages()
    }

    spec fn live_host_well_formed(self, id: HostID) -> bool {
        let host = self.host_states.index(id);
        let successors = host.successors();
        host.id() == id && id.well_formed() && successors.len() == R
            && (forall |i: int| 0 <= i < successors.len()
                ==> (#[trigger] successors[i]).well_formed())
            && host.pending_stabilization_is_closer()
    }

    pub(crate) closed spec fn live_hosts_well_formed(self) -> bool {
        forall |id: HostID| #[trigger] self.is_member(id) ==> self.live_host_well_formed(id)
    }

    pub(super) proof fn well_formed_hosts_have_fixed_successor_lengths(self)
        requires self.live_hosts_well_formed(),
        ensures self.fixed_successor_lengths(),
    {
    }

    pub(super) proof fn live_host_pointer_guards(self, member: HostID)
        requires self.live_hosts_well_formed(), self.is_member(member),
        ensures
            self.host_states.index(member).id() == member,
            self.host_states.index(member).pending_stabilization_is_closer(),
    {
    }

    /// A list-changing step either drops a dead head or copies a live peer's current list.
    pub(super) proof fn changed_successor_list_source(
        self, prev: Self, member: HostID,
    ) -> (source: Option<HostID>)
        requires
            self.next_non_join_with_current_replies(prev),
            prev.live_hosts_well_formed(),
            prev.is_member(member), self.is_member(member),
            self.host_states.index(member).successors() != prev.host_states.index(member).successors(),
        ensures
            ({
                let old = prev.host_states.index(member).successors();
                let new = self.host_states.index(member).successors();
                old.len() > 0 && match source {
                    Some(peer) => prev.is_member(peer) && new[0] == peer
                        && prev.host_states.index(peer).successors().len() == R
                        && new == seq![peer] + prev.host_states.index(peer).successors().take((R - 1) as int),
                    None => !prev.is_member(old[0]) && new == old.skip(1).push(old.last().clockwise_next()),
                }
            }),
    {
        broadcast use vstd::map::group_map_lemmas;
        broadcast use vstd::seq::group_seq_axioms;

        let label = choose |label: SystemAction|
            #[trigger] self.non_join_action_with_current_replies(prev, label);
        let (id, action, sent) = match label {
            SystemAction::Host { id, action, sent, .. } => (id, action, sent),
            _ => {
                assert(false);
                return None;
            },
        };
        assert(id == member);
        let old_host = prev.host_states.index(member);
        let new_host = self.host_states.index(member);
        let received = action.received_packet();
        new_host.action_projects_to_step(&old_host, prev.host_states, action, sent);
        new_host.live_step_successor_effect(&old_host, prev.host_states, received, sent);
        if let Some(packet) = received {
            let (peer, _) = packet.stabilization_reply().unwrap();
            assert(seq![peer][0] == peer);
            Some(peer)
        } else {
            None
        }
    }

    pub(super) proof fn best_successor_index_does_not_increase(
        self, prev: Self, member: HostID, index: int,
    ) -> (new_index: int)
        requires
            self.next_non_join_with_current_replies(prev),
            prev.live_hosts_well_formed(),
            forall |id: HostID| #[trigger] self.is_member(id) == prev.is_member(id),
            prev.is_member(member),
            prev.is_best_succ(member, index),
        ensures self.is_best_succ(member, new_index), new_index <= index,
    {
        broadcast use vstd::seq::group_seq_axioms;

        let old = prev.host_states.index(member).successors();
        let new = self.host_states.index(member).successors();
        let witness = if new == old {
            index
        } else {
            let source = self.changed_successor_list_source(prev, member);
            if let Some(peer) = source {
                assert(self.is_member(peer));
                0
            } else {
                assert(index > 0);
                assert(new[index - 1] == old[index]);
                index - 1
            }
        };
        self.first_live_successor_at_or_before(member, witness)
    }

    pub(crate) open spec fn has_current_stabilization_reply(self, received: Option<Packet>) -> bool {
        match received {
            Some(packet) => match packet.stabilization_reply() {
                Some((peer, snapshot)) =>
                    self.is_member(peer) && self.host_states.index(peer).successors() == snapshot,
                None => true,
            },
            None => true,
        }
    }

    /// The covered steps of the packet model. When a reply changes a live
    /// host's list, it must provide the live peer's current list, as in Zave's
    /// atomic query abstraction.
    pub(super) closed spec fn next_non_join_with_current_replies(self, prev: Self) -> bool {
        exists |label: SystemAction| #[trigger] self.non_join_action_with_current_replies(prev, label)
    }

    spec fn non_join_action_with_current_replies(self, prev: Self, label: SystemAction) -> bool {
        self.next_with_action(prev, label)
            && self.list_changing_reply_is_current(prev, label)
            && match label {
                SystemAction::Host { id, .. } => self.is_member(id) ==> prev.is_member(id),
                _ => true,
            }
    }

    pub(crate) open spec fn list_changing_reply_is_current(self, prev: Self, label: SystemAction) -> bool {
        match label {
            SystemAction::Host { id, action, .. } => {
                self.is_member(id) && self.host_states.index(id).successors()
                    != prev.host_states.index(id).successors()
                    ==> prev.has_current_stabilization_reply(action.received_packet())
            },
            _ => true,
        }
    }

    pub(super) proof fn init_establishes_invariant(self)
        requires self.init(),
        ensures self.invariant(), self.live_hosts_well_formed(), self.fixed_successor_lengths(),
    {
        assert forall |id: HostID| #[trigger] self.is_member(id)
            implies self.live_host_well_formed(id) by {
            let host = self.host_states.index(id);
            host.valid_id_and_successors();
            host.initial_request_state_has_closer_pending_stabilization();
        }
    }

    pub(super) proof fn non_join_step_preserves_invariant(self, prev: Self)
        requires
            prev.invariant(),
            prev.live_hosts_well_formed(),
            self.next_non_join_with_current_replies(prev),
        ensures
            self.next(prev),
            self.invariant(),
            self.live_hosts_well_formed(),
            self.fixed_successor_lengths(),
    {
        broadcast use vstd::map::group_map_lemmas;

        let label = choose |label: SystemAction| #[trigger] self.non_join_action_with_current_replies(prev, label);
        assert(self.next_with_action(prev, label));
        let (id, action, sent) = match label {
            SystemAction::Stutter => return,
            SystemAction::Register { id } => {
                self.host_states.index(id).registration_is_inactive();
                self.preserve_invariant_with_same_members(prev, id);
                return;
            },
            SystemAction::Host { id, action, sent, .. } => (id, action, sent),
        };
        if action.is_discard() {
            self.packet_discard_stutters(prev, id, action, sent);
            return;
        }
        if prev.is_member(id) && !self.is_member(id) {
            // Failure's system guard gives the invariant in the post-state.
            assert(self.invariant());
            assert forall |survivor: HostID| #[trigger] self.is_member(survivor)
                implies self.live_host_well_formed(survivor) by {
                assert(survivor != id);
                assert(self.host_states.index(survivor) == prev.host_states.index(survivor));
                assert(prev.is_member(survivor));
            }
        } else {
            if self.is_member(id) {
                let old_host = prev.host_states.index(id);
                let new_host = self.host_states.index(id);
                let received = action.received_packet();
                new_host.action_projects_to_step(&old_host, prev.host_states, action, sent);
                new_host.step_keeps_closer_pending_stabilization(
                    &old_host, prev.host_states, received, sent,
                );
                new_host.live_step_successor_effect(&old_host, prev.host_states, received, sent);
                if old_host.successors() != new_host.successors() {
                    if let Some(packet) = received {
                        let (peer, _) = packet.stabilization_reply().unwrap();
                        self.stabilization_reply_preserves_list(prev, id, peer);
                    } else {
                        self.successor_timeout_preserves_list(prev, id);
                    }
                }
            }
            self.preserve_invariant_with_same_members(prev, id);
        }
    }

    /// Transfer the old principals and live-successor witnesses after changing
    /// at most one member's list.
    proof fn preserve_invariant_with_same_members(self, prev: Self, changed: HostID)
        requires
            prev.invariant(),
            prev.live_hosts_well_formed(),
            forall |id: HostID| #[trigger] self.is_member(id) == prev.is_member(id),
            forall |id: HostID| id != changed && #[trigger] self.is_member(id)
                ==> self.host_states.index(id) == prev.host_states.index(id),
            self.is_member(changed) ==> self.live_host_well_formed(changed),
            self.is_member(changed)
                && self.host_states.index(changed).successors() != prev.host_states.index(changed).successors()
                ==> self.has_live_successor(changed) && self.preserves_principals_in_list(prev, changed),
        ensures self.invariant(), self.live_hosts_well_formed(),
    {
        assert forall |id: HostID| #[trigger] self.is_member(id)
            implies self.has_live_successor(id) by {
            if id != changed || self.host_states.index(id).successors() == prev.host_states.index(id).successors() {
                let successors = prev.host_states.index(id).successors();
                let witness = choose |s: HostID| successors.contains(s) && prev.is_member(s);
                assert(self.is_member(witness));
            }
        }
        assert forall |id: HostID| #[trigger] self.is_member(id)
            implies self.live_host_well_formed(id) by {
            if id != changed {
                assert(prev.is_member(id));
            }
        }
        self.preserve_principal_count(prev, changed);
    }

    proof fn preserve_principal_count(self, prev: Self, changed: HostID)
        requires
            prev.sufficient_principals(),
            forall |id: HostID| #[trigger] self.is_member(id) == prev.is_member(id),
            forall |id: HostID| id != changed && #[trigger] self.is_member(id)
                ==> self.host_states.index(id) == prev.host_states.index(id),
            self.is_member(changed)
                && self.host_states.index(changed).successors() != prev.host_states.index(changed).successors()
                ==> self.preserves_principals_in_list(prev, changed),
        ensures self.sufficient_principals(),
    {
        broadcast use vstd::set::lemma_set_filter;

        assert forall |principal: HostID| #[trigger] prev.principals().contains(principal)
            implies self.principals().contains(principal) by {
            assert(self.is_member(principal));
            self.preserve_principal(prev, changed, principal);
        }
        lemma_len_subset(prev.principals(), self.principals());
    }

    proof fn preserve_principal(self, prev: Self, changed: HostID, principal: HostID)
        requires
            prev.is_principal(principal),
            self.is_member(principal),
            forall |id: HostID| #[trigger] self.is_member(id) ==> prev.is_member(id),
            forall |id: HostID| id != changed && #[trigger] self.is_member(id)
                ==> self.host_states.index(id) == prev.host_states.index(id),
            self.is_member(changed)
                && self.host_states.index(changed).successors() != prev.host_states.index(changed).successors()
                ==> self.preserves_principals_in_list(prev, changed),
        ensures self.is_principal(principal),
    {
        assert forall |id: HostID| #[trigger] self.is_member(id) implies ({
            let extended = self.extended_successor_list(id);
            forall |i: int| 0 <= i && i + 1 < extended.len()
                ==> !(#[trigger] between(extended[i], principal, extended[i + 1]))
        }) by {
            let extended = self.extended_successor_list(id);
            assert forall |i: int| 0 <= i && i + 1 < extended.len()
                implies !(#[trigger] between(extended[i], principal, extended[i + 1])) by {
                if id != changed || self.host_states.index(id).successors() == prev.host_states.index(id).successors() {
                    assert(self.extended_successor_list(id) == prev.extended_successor_list(id));
                    prev.principal_not_skipped(id, principal, i);
                }
            }
        }
    }

    spec fn preserves_principals_in_list(self, prev: Self, id: HostID) -> bool {
        let extended = self.extended_successor_list(id);
        forall |principal: HostID, i: int|
            prev.is_principal(principal) && 0 <= i && i + 1 < extended.len()
                ==> !(#[trigger] between(extended[i], principal, extended[i + 1]))
    }

    proof fn successor_timeout_preserves_list(self, prev: Self, id: HostID)
        requires
            prev.invariant(),
            prev.live_hosts_well_formed(),
            prev.is_member(id),
            self.is_member(id),
            self.host_states.index(id).id() == id,
            self.host_states.index(id).pending_stabilization_is_closer(),
            forall |member: HostID| #[trigger] self.is_member(member) == prev.is_member(member),
            !prev.is_member(prev.host_states.index(id).successors()[0]),
            self.host_states.index(id).successors() == prev.host_states.index(id).successors().skip(1)
                .push(prev.host_states.index(id).successors().last().clockwise_next()),
        ensures
            self.live_host_well_formed(id),
            self.has_live_successor(id),
            self.preserves_principals_in_list(prev, id),
    {
        broadcast use vstd::seq::group_seq_axioms;

        let old = prev.host_states.index(id).successors();
        let new = self.host_states.index(id).successors();
        let tail = old.last();
        assert(tail == old[R - 1]);
        consecutive_positions_skip_none(tail, id);
        assert forall |i: int| 0 <= i < new.len() implies (#[trigger] new[i]).well_formed() by {
            if i < R - 1 {
                assert(new[i] == old[i + 1]);
            }
        }

        let live = choose |s: HostID| old.contains(s) && prev.is_member(s);
        let i = choose |i: int| 0 <= i < old.len() && old[i] == live;
        assert(i > 0 && new[i - 1] == live);
        assert(new.contains(live));
        assert(self.is_member(live));

        let extended = self.extended_successor_list(id);
        let old_extended = prev.extended_successor_list(id);
        assert forall |principal: HostID, i: int|
            prev.is_principal(principal) && 0 <= i && i + 1 < extended.len()
            implies !(#[trigger] between(extended[i], principal, extended[i + 1])) by {
            if i == 0 {
                assert(old_extended[1] == old[0]);
                prev.principal_not_skipped_by_prefix(id, principal, 2);
                assert(extended[0] == id && extended[1] == old_extended[2]);
            } else if i < R - 1 {
                prev.principal_not_skipped(id, principal, i + 1);
                assert(extended[i] == old_extended[i + 1]);
                assert(extended[i + 1] == old_extended[i + 2]);
            } else {
                consecutive_positions_skip_none(tail, principal);
                assert(extended[i] == tail && extended[i + 1] == tail.clockwise_next());
            }
        }
    }

    proof fn stabilization_reply_preserves_list(self, prev: Self, id: HostID, peer: HostID)
        requires
            prev.live_hosts_well_formed(),
            prev.is_member(id),
            prev.is_member(peer),
            self.is_member(id),
            self.is_member(peer),
            self.host_states.index(id).id() == id,
            self.host_states.index(id).pending_stabilization_is_closer(),
            peer == prev.host_states.index(id).successors()[0]
                || between(id, peer, prev.host_states.index(id).successors()[0]),
            self.host_states.index(id).successors()
                == seq![peer] + prev.host_states.index(peer).successors().take((R - 1) as int),
        ensures
            self.live_host_well_formed(id),
            self.has_live_successor(id),
            self.preserves_principals_in_list(prev, id),
    {
        broadcast use vstd::seq::group_seq_axioms;

        let old_head = prev.host_states.index(id).successors()[0];
        let copied = prev.host_states.index(peer).successors();
        let new = self.host_states.index(id).successors();
        assert(new.len() == R);
        assert(seq![peer][0] == peer);
        assert(new[0] == peer);
        assert(new.contains(peer));
        assert forall |i: int| 0 <= i < new.len() implies (#[trigger] new[i]).well_formed() by {
            if i > 0 {
                assert(new[i] == copied[i - 1]);
            }
        }

        let extended = self.extended_successor_list(id);
        let original = prev.extended_successor_list(id);
        let source = prev.extended_successor_list(peer);
        assert forall |principal: HostID, i: int|
            prev.is_principal(principal) && 0 <= i && i + 1 < extended.len()
            implies !(#[trigger] between(extended[i], principal, extended[i + 1])) by {
            if i == 0 {
                assert(original[0] == id && original[1] == old_head);
                prev.principal_not_skipped(id, principal, 0);
                assert(extended[0] == id && extended[1] == peer);
                clockwise_order(id, id, principal, old_head);
                clockwise_order(id, id, peer, old_head);
                clockwise_order(id, id, principal, peer);
            } else {
                prev.principal_not_skipped(peer, principal, i - 1);
                assert(extended[i] == source[i - 1] && extended[i + 1] == source[i]);
            }
        }
    }
}

impl SpecExecution {
    /// A list-changing stabilization reply carries the live sender's list at dispatch.
    pub(crate) open spec fn list_changing_replies_are_current(self) -> bool {
        forall |t: nat| self.trace(t + 1).list_changing_reply_is_current(
            self.trace(t), #[trigger] (self.actions)(t),
        )
    }

    /// A remaining proof obligation for the join transition.
    pub(crate) open spec fn join_preserves_at(self, t: nat) -> bool {
        self.is_join(t) && self.trace(t).invariant() && self.trace(t).live_hosts_well_formed()
            ==> self.trace(t + 1).invariant() && self.trace(t + 1).live_hosts_well_formed()
    }

    /// Joins preserve the invariant and well-formedness. Other edges satisfy
    /// the checked non-join transition relation for current replies.
    pub(crate) closed spec fn invariant_preservation_assumptions(self) -> bool {
        forall |t: nat| {
            let before = self.trace(t);
            let after = self.trace(t + 1);
            if #[trigger] self.is_join(t) {
                self.join_preserves_at(t)
            } else {
                after.next_non_join_with_current_replies(before)
            }
        }
    }

    pub(crate) proof fn establish_preservation_without_joins(self)
        requires
            self.is_valid(),
            self.list_changing_replies_are_current(),
            forall |t: nat| !#[trigger] self.is_join(t),
        ensures self.invariant_preservation_assumptions(),
    {
        assert forall |t: nat| #[trigger] self.join_preserves_at(t) by {};
        self.establish_preservation();
    }

    pub(crate) proof fn establish_preservation(self)
        requires
            self.is_valid(),
            self.list_changing_replies_are_current(),
            forall |t: nat| #[trigger] self.join_preserves_at(t),
        ensures self.invariant_preservation_assumptions(),
    {
        assert forall |t: nat| !#[trigger] self.is_join(t)
            implies self.trace(t + 1).next_non_join_with_current_replies(self.trace(t)) by {
            assert(self.valid_step_at(t));
            let label = (self.actions)(t);
            let before = self.trace(t);
            let after = self.trace(t + 1);
            assert(after.next_with_action(before, label));
            assert(after.list_changing_reply_is_current(before, label));
            if let SystemAction::Host { id, .. } = label {
                if after.is_member(id) && !before.is_member(id) {
                    assert(self.is_join(t));
                }
            }
            assert(after.non_join_action_with_current_replies(before, label));
        };
    }

    pub(super) proof fn covered_non_join_step(self, t: nat)
        requires self.invariant_preservation_assumptions(), !self.is_join(t),
        ensures self.trace(t + 1).next_non_join_with_current_replies(self.trace(t)),
    {
    }

    /// Induction on the prefix ending at `t`.
    pub(crate) proof fn invariant_holds_at(self, t: nat)
        requires
            self.is_valid(),
            self.invariant_preservation_assumptions(),
        ensures
            self.trace(t).invariant(),
            self.trace(t).live_hosts_well_formed(),
            self.trace(t).fixed_successor_lengths(),
        decreases t,
    {
        if t == 0 {
            self.trace(0).init_establishes_invariant();
        } else {
            let prev = (t - 1) as nat;
            self.invariant_holds_at(prev);
            if !self.is_join(prev) {
                self.trace(t).non_join_step_preserves_invariant(self.trace(prev));
            }
        }
        self.trace(t).well_formed_hosts_have_fixed_successor_lengths();
    }

    pub(crate) proof fn ring_safety_holds_at(self, t: nat)
        requires self.is_valid(), self.invariant_preservation_assumptions(),
        ensures self.trace(t).has_ring_safety(),
    {
        self.invariant_holds_at(t);
        self.trace(t).invariant_implies_successor_list_properties();
        self.trace(t).invariant_implies_ring_properties();
    }
}

}
