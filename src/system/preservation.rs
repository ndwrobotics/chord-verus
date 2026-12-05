use super::{SpecState, SystemAction};
use crate::{
    hosts::{HostAction, Packet, R},
    ring::{between, clockwise_order, consecutive_positions_skip_none, HostID},
};
use vstd::{prelude::*, set_lib::lemma_len_subset};

verus! {

impl SpecState {
    pub(crate) closed spec fn maintenance_safe(self) -> bool {
        self.invariant() && self.live_hosts_well_formed()
    }

    pub(crate) proof fn maintenance_preserves_safety(self, before: Self)
        requires before.maintenance_safe(), self.next_non_join_with_current_replies(before),
        ensures self.maintenance_safe(),
    {
        self.non_join_step_preserves_invariant(before);
    }

    pub(crate) proof fn initial_maintenance_is_safe(self)
        requires self.init(),
        ensures
            self.maintenance_safe(), self.host_states.dom().len() == R + 1,
            forall |id: HostID| #[trigger] self.is_member(id) ==>
                self.host_states.index(id).next_request_id == 0,
    {
        self.init_establishes_invariant();
        assert forall |id: HostID| #[trigger] self.is_member(id)
            implies self.host_states.index(id).next_request_id == 0 by {
            assert(self.host_states.contains_key(id));
        };
    }

    pub(crate) proof fn maintenance_has_member(self) -> (member: HostID)
        requires self.maintenance_safe(),
        ensures self.is_member(member),
    {
        self.principal_outside(Set::empty())
    }

    pub(crate) proof fn join_preserves_maintenance_safety(self, before: Self, label: SystemAction)
        requires
            before.maintenance_safe(), self.next_with_action(before, label),
            label matches SystemAction::Host { id, action: HostAction::Join { .. }, .. } && id.well_formed(),
        ensures self.maintenance_safe(),
    {
        self.join_preserves_invariant(before, label);
    }

    pub(crate) proof fn maintenance_member(self, id: HostID)
        requires self.maintenance_safe(), self.is_member(id),
        ensures
            self.host_states.index(id).id() == id, id.well_formed(),
            self.host_states.index(id).successors().len() == R,
            exists |i: int| 0 <= i < R && #[trigger] self.is_member(self.host_states.index(id).successors()[i]),
    {
        let successors = self.host_states.index(id).successors();
        let peer = choose |peer: HostID| #[trigger] successors.contains(peer) && self.is_member(peer);
        successors.lemma_contains_to_index(peer);
    }

    spec fn live_host_well_formed(self, id: HostID) -> bool {
        let host = self.host_states.index(id);
        let successors = host.successors();
        host.id() == id && id.well_formed() && successors.len() == R
            && (forall |i: int| 0 <= i < successors.len()
                ==> (#[trigger] successors[i]).well_formed())
            && host.pending_stabilization_is_closer()
    }

    pub(super) closed spec fn live_hosts_well_formed(self) -> bool {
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
    pub(crate) closed spec fn next_non_join_with_current_replies(self, prev: Self) -> bool {
        exists |label: SystemAction| #[trigger] self.non_join_action_with_current_replies(prev, label)
    }

    pub(crate) proof fn label_non_join_with_current_reply(self, prev: Self, label: SystemAction)
        requires
            self.next_with_action(prev, label),
            match label {
                SystemAction::Host { id, action, .. } =>
                    (self.is_member(id) ==> prev.is_member(id))
                        && prev.has_current_stabilization_reply(action.received_packet()),
                _ => true,
            },
        ensures self.next_non_join_with_current_replies(prev),
    {
        assert(self.non_join_action_with_current_replies(prev, label));
    }

    spec fn non_join_action_with_current_replies(self, prev: Self, label: SystemAction) -> bool {
        self.next_with_action(prev, label) && match label {
            SystemAction::Host { id, action, .. } => {
                (self.is_member(id) ==> prev.is_member(id))
                    && (self.is_member(id) && self.host_states.index(id).successors()
                        != prev.host_states.index(id).successors()
                        ==> prev.has_current_stabilization_reply(action.received_packet()))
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
                self.preserve_invariant_with_added_member_or_updated_list(prev, id);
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
            self.preserve_invariant_with_added_member_or_updated_list(prev, id);
        }
    }

    pub(super) proof fn join_preserves_invariant(self, prev: Self, label: SystemAction)
        requires
            prev.invariant(), prev.live_hosts_well_formed(),
            self.next_with_action(prev, label),
            label matches SystemAction::Host { id, action: HostAction::Join { .. }, .. }
                && id.well_formed(),
        ensures self.invariant(), self.live_hosts_well_formed(),
    {
        broadcast use vstd::map::group_map_lemmas;
        broadcast use vstd::seq::group_seq_axioms;
        let (id, contact) = match label {
            SystemAction::Host { id, action: HostAction::Join { contact }, .. } => (id, contact),
            _ => { assert(false); return; },
        };
        let successors = prev.host_states.index(contact).successors();
        assert(self.is_member(id) && !prev.is_member(id) && prev.is_member(contact));
        assert(prev.live_host_well_formed(contact));
        assert(self.host_states.index(id).successors() == successors);
        assert(self.host_states.index(id).pending_request.is_none());
        self.host_states.index(id).idle_has_closer_pending_stabilization();
        assert(successors.len() == R);
        assert forall |i: int| 0 <= i < successors.len()
            implies (#[trigger] successors[i]).well_formed() by {};
        assert(self.live_host_well_formed(id));
        let witness = choose |successor: HostID| #[trigger] successors.contains(successor) && prev.is_member(successor);
        assert(self.is_member(witness));
        assert(self.has_live_successor(id));
        let extended = self.extended_successor_list(id);
        let copied = prev.extended_successor_list(contact);
        assert forall |principal: HostID, i: int|
            prev.is_principal(principal) && 0 <= i && i + 1 < extended.len()
            implies !(#[trigger] between(extended[i], principal, extended[i + 1])) by {
            prev.principal_not_skipped(contact, principal, i);
            if i == 0 {
                assert(between(contact, id, successors[0]));
                assert(!between(contact, principal, successors[0]));
            } else {
                assert(extended[i] == copied[i]);
            }
            assert(extended[i + 1] == copied[i + 1]);
        };
        self.preserve_invariant_with_added_member_or_updated_list(prev, id);
    }

    /// Transfer the old principals and live-successor witnesses after changing
    /// at most one member's list.
    proof fn preserve_invariant_with_added_member_or_updated_list(self, prev: Self, changed: HostID)
        requires
            prev.invariant(),
            prev.live_hosts_well_formed(),
            forall |id: HostID| #[trigger] prev.is_member(id) ==> self.is_member(id),
            forall |id: HostID| id != changed && #[trigger] self.is_member(id) ==> prev.is_member(id),
            forall |id: HostID| id != changed && #[trigger] self.is_member(id)
                ==> self.host_states.index(id) == prev.host_states.index(id),
            self.is_member(changed) ==> self.live_host_well_formed(changed),
            self.is_member(changed)
                && (!prev.is_member(changed)
                    || self.host_states.index(changed).successors() != prev.host_states.index(changed).successors())
                ==> self.has_live_successor(changed) && self.preserves_principals_in_list(prev, changed),
        ensures self.invariant(), self.live_hosts_well_formed(),
    {
        assert forall |id: HostID| #[trigger] self.is_member(id)
            implies self.has_live_successor(id) by {
            if id != changed || (prev.is_member(id)
                && self.host_states.index(id).successors() == prev.host_states.index(id).successors()) {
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
            forall |id: HostID| #[trigger] prev.is_member(id) ==> self.is_member(id),
            forall |id: HostID| id != changed && #[trigger] self.is_member(id) ==> prev.is_member(id),
            forall |id: HostID| id != changed && #[trigger] self.is_member(id)
                ==> self.host_states.index(id) == prev.host_states.index(id),
            self.is_member(changed)
                && (!prev.is_member(changed)
                    || self.host_states.index(changed).successors() != prev.host_states.index(changed).successors())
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
            forall |id: HostID| id != changed && #[trigger] self.is_member(id) ==> prev.is_member(id),
            forall |id: HostID| id != changed && #[trigger] self.is_member(id)
                ==> self.host_states.index(id) == prev.host_states.index(id),
            self.is_member(changed)
                && (!prev.is_member(changed)
                    || self.host_states.index(changed).successors() != prev.host_states.index(changed).successors())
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
                if id != changed || (prev.is_member(id)
                && self.host_states.index(id).successors() == prev.host_states.index(id).successors()) {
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

}
