//! At-most-once handling and eventual liveness of installed predecessors.
//!
//! A notification can outlive its sender. Without duplicate protection, replaying
//! a notification from a failed node could repeatedly install that node as a
//! predecessor, even after membership has stopped changing.
//!
//! 1. The first handling of a trigger starts rectification and records its
//!    sender and sequence number. The record survives failure and rejoin, so a
//!    repeated delivery cannot start a second rectification.
//! 2. Old notifications from departed senders cannot start rectification
//!    after the first maintenance window. A fresh stabilization in the second window
//!    witnesses that the recipient has retired the pending rectification.
//! 3. Trace any installation after the cutoff back through the pending request
//!    to the trigger that started it. A trigger from before stable membership
//!    would have had a stabilization start while its request was still pending,
//!    a contradiction. A trigger sent during stable membership came from a live
//!    host that is still live when the installation happens.
//!
//! This covers predecessor assignments after either a reply or a timeout
//! on the current predecessor query.

use super::{MaintenanceWindow, SpecExecution, SystemAction};
use crate::{hosts::{HostAction, Packet}, ring::HostID};
use vstd::prelude::*;

verus! {

impl SpecExecution {
    proof fn recorded_trigger_was_handled(self, id: HostID, trigger: (HostID, nat), at: nat)
        -> (handled: nat)
        requires
            self.is_valid(), self.trace(at).host_states.contains_key(id),
            self.trace(at).host_states.index(id).handled_rectify_trigger(trigger),
        ensures
            handled < at,
            (self.actions)(handled) matches SystemAction::Host {
                id: acting, action: HostAction::HandlePacket { packet }, received_from: Some(origin), ..
            } && acting == id && packet.rectify_trigger() == Some(trigger)
                && origin < handled && (self.actions)(origin).sent_packet() == Some(packet),
        decreases at,
    {
        broadcast use vstd::map::group_map_lemmas;

        let after = self.trace(at);
        let host = after.host_states.index(id);
        if at == 0 {
            assert(host.has_initial_request_state());
            host.initial_request_state_has_no_recorded_trigger(trigger);
            assert(false);
            return 0;
        }
        let prev = (at - 1) as nat;
        let before = self.trace(prev);
        assert(self.valid_step_at(prev));
        if !before.host_states.contains_key(id) {
            assert(after.registers_host(before, id));
            assert(host.init());
            host.initial_request_state_has_no_recorded_trigger(trigger);
            assert(false);
            return 0;
        }
        let old = before.host_states.index(id);
        if old.handled_rectify_trigger(trigger) {
            self.recorded_trigger_was_handled(id, trigger, prev)
        } else {
            let (acting, action, sent) = match (self.actions)(prev) {
                SystemAction::Host { id, action, sent, .. } => (id, action, sent),
                _ => {
                    assert(false);
                    return 0;
                },
            };
            assert(acting == id);
            host.newly_recorded_rectify_trigger(&old, before.host_states, action, sent, trigger);
            prev
        }
    }

    proof fn rectify_trigger_sent_once(self, first: nat, second: nat, trigger: (HostID, nat))
        requires
            self.is_valid(),
            (self.actions)(first).sent_packet() matches Some(a) && a.rectify_trigger() == Some(trigger),
            (self.actions)(second).sent_packet() matches Some(b) && b.rectify_trigger() == Some(trigger),
        ensures first == second,
    {
        if first != second {
            let earlier = if first < second { first } else { second };
            let later = if first < second { second } else { first };
            self.rectify_send_uses_counter(earlier, trigger);
            self.rectify_send_uses_counter(later, trigger);
            self.request_counter_does_not_decrease(trigger.0, earlier + 1, later);
        }
    }

    proof fn rectify_send_uses_counter(self, at: nat, trigger: (HostID, nat))
        requires
            self.is_valid(),
            (self.actions)(at).sent_packet() matches Some(packet) && packet.rectify_trigger() == Some(trigger),
        ensures
            self.trace(at + 1).host_states.contains_key(trigger.0),
            self.trace(at + 1).host_states.index(trigger.0).request_counter() == trigger.1 + 1,
            self.trace(at).host_states.index(trigger.0).request_counter() == trigger.1,
    {
        assert(self.valid_step_at(at));
        if let SystemAction::Host { id, action, sent: Some(packet), .. } = (self.actions)(at) {
            let before = self.trace(at).host_states;
            self.trace(at + 1).host_states.index(id).sent_rectify_trigger_uses_allocated_id(
                &before.index(id), before, action, packet,
            );
        }
    }

    pub(super) proof fn bounded_rectify_send_is_handled(self, window: MaintenanceWindow, sent_at: nat, packet: Packet) -> (handled: nat)
        requires
            self.is_valid(), self.bounded_dispatch(window),
            window.stable_from <= sent_at, sent_at + 1 + window.gap <= window.end,
            (self.actions)(sent_at).sent_packet() == Some(packet), packet.rectify_trigger().is_some(),
            self.trace(sent_at + 1).is_member(packet.endpoints().0),
            self.trace(sent_at + 1).is_member(packet.endpoints().1),
        ensures
            sent_at < handled < sent_at + 1 + window.gap,
            (self.actions)(handled) matches SystemAction::Host {
                id, action: HostAction::HandlePacket { packet: received }, received_from: Some(origin), ..
            } && origin == sent_at && received == packet && id == packet.endpoints().1,
    {
        assert(self.live_send_recipient(sent_at) == Some(packet.endpoints().1));
        let at = choose |at: nat| sent_at < at < sent_at + 1 + window.gap && #[trigger] self.dispatches_send(at, sent_at);
        assert(self.valid_step_at(at));
        let (id, action, sent) = match (self.actions)(at) {
            SystemAction::Host { id, action, sent, .. } => (id, action, sent),
            _ => {
                assert(false);
                return 0;
            },
        };
        let before = self.trace(at).host_states;
        let old = before.index(id);
        let new = self.trace(at + 1).host_states.index(id);
        match action {
            HostAction::HandlePacket { packet: received } => {
                assert(received == packet);
                new.handled_rectify_trigger_effect(&old, before, received, sent);
                at
            },
            HostAction::DiscardDuplicateRectifyTrigger { packet: received } => {
                assert(received == packet);
                new.discarded_rectify_trigger_was_recorded(&old, before, received, sent);
                let trigger = packet.rectify_trigger().unwrap();
                let handled = self.recorded_trigger_was_handled(id, trigger, at);
                if let SystemAction::Host { received_from: Some(origin), .. } = (self.actions)(handled) {
                    self.rectify_trigger_sent_once(origin, sent_at, trigger);
                }
                handled
            },
            HostAction::DiscardStaleReply { packet: received } => {
                assert(received == packet);
                new.stale_reply_is_not_rectify_trigger(&old, before, packet, sent);
                assert(false);
                0
            },
            HostAction::DiscardObsoleteStabilizationReply { packet: received } => {
                assert(received == packet);
                assert(packet.stabilization_reply().is_some());
                assert(packet.rectify_trigger().is_none());
                assert(false);
                0
            },
            _ => {
                assert(false);
                0
            },
        }
    }

    /// The receiving host, candidate, and send edge of a handled notification.
    spec fn rectify_handling_at(self, at: nat) -> Option<(HostID, HostID, nat)> {
        match (self.actions)(at) {
            SystemAction::Host {
                id, action: HostAction::HandlePacket { packet }, received_from: Some(origin), ..
            } => match packet.rectify_trigger() {
                Some((candidate, _)) => Some((id, candidate, origin)),
                None => None,
            },
            _ => None,
        }
    }

    spec fn handles_rectify_send(self, at: nat, sent_at: nat) -> bool {
        self.rectify_handling_at(at) matches Some((_, _, origin)) && origin == sent_at
    }

    pub(super) open spec fn rectify_installation_at(self, at: nat) -> Option<HostID> {
        match (self.actions)(at) {
            SystemAction::Host { id, action, .. } =>
                self.trace(at).host_states.index(id).rectify_installation(action),
            _ => None,
        }
    }

    proof fn rectify_handling_records_trigger(self, at: nat, sent_at: nat)
        requires self.is_valid(), self.handles_rectify_send(at, sent_at),
        ensures
            sent_at < at,
            (self.actions)(sent_at).sent_packet() matches Some(packet)
                && (packet.rectify_trigger() matches Some(trigger) && {
                let recipient = packet.endpoints().1;
                self.rectify_handling_at(at) == Some((recipient, trigger.0, sent_at))
                    && self.trace(at).host_states.contains_key(recipient)
                    && !self.trace(at).host_states.index(recipient).handled_rectify_trigger(trigger)
                    && self.trace(at + 1).host_states.contains_key(recipient)
                    && self.trace(at + 1).host_states.index(recipient).handled_rectify_trigger(trigger)
            }),
    {
        assert(self.valid_step_at(at));
        if let SystemAction::Host { id, action: HostAction::HandlePacket { packet }, sent, .. }
            = (self.actions)(at)
        {
            let before = self.trace(at).host_states;
            self.trace(at + 1).host_states.index(id).handled_rectify_trigger_effect(
                &before.index(id), before, packet, sent,
            );
        }
    }

    /// A pending candidate came from a handled trigger and remains pending until this state.
    proof fn pending_rectify_candidate_origin(self, id: HostID, at: nat, candidate: HostID)
        -> (origin: (nat, nat))
        requires
            self.is_valid(), self.trace(at).is_member(id),
            self.trace(at).host_states.index(id).pending_rectify_candidate() == Some(candidate),
        ensures
            origin.0 < at,
            self.rectify_handling_at(origin.0) == Some((id, candidate, origin.1)),
            forall |t: nat| origin.0 < t <= at ==> self.trace(t).host_states.contains_key(id)
                && #[trigger] self.trace(t).host_states.index(id).pending_rectify_candidate() == Some(candidate),
        decreases at,
    {
        broadcast use vstd::map::group_map_lemmas;

        if at == 0 {
            self.trace(0).host_states.index(id).initial_request_state_has_no_rectify_candidate();
            assert(false);
            return (0, 0);
        }
        let prev = (at - 1) as nat;
        let before = self.trace(prev);
        let after = self.trace(at);
        assert(self.valid_step_at(prev));
        if before.is_member(id) && before.host_states.index(id).pending_rectify_candidate() == Some(candidate) {
            let origin = self.pending_rectify_candidate_origin(id, prev, candidate);
            assert forall |t: nat| origin.0 < t <= at implies self.trace(t).host_states.contains_key(id)
                && #[trigger] self.trace(t).host_states.index(id).pending_rectify_candidate() == Some(candidate) by {
                if t < at {
                    assert(t <= prev);
                    assert(self.trace(t).host_states.index(id).pending_rectify_candidate() == Some(candidate));
                }
            }
            origin
        } else {
            if let SystemAction::Register { .. } = (self.actions)(prev) {
                if !before.host_states.contains_key(id) {
                    after.host_states.index(id).registration_is_inactive();
                    assert(false);
                }
            }
            let (acting, action, sent, received_from) = match (self.actions)(prev) {
                SystemAction::Host { id, action, sent, received_from } => (id, action, sent, received_from),
                _ => {
                    assert(false);
                    return (0, 0);
                },
            };
            assert(acting == id);
            after.host_states.index(id).pending_rectify_candidate_origin_step(
                &before.host_states.index(id), before.host_states, action, sent, candidate,
            );
            assert(received_from.is_some());
            assert forall |t: nat| prev < t <= at implies self.trace(t).host_states.contains_key(id)
                && #[trigger] self.trace(t).host_states.index(id).pending_rectify_candidate() == Some(candidate) by {};
            (prev, received_from.unwrap())
        }
    }

    /// Old notifications can only start rectification in the first window.
    /// The second window retires any such work, as witnessed by a fresh start.
    pub(super) proof fn bounded_live_rectify_installations(self, window: MaintenanceWindow)
        requires
            self.is_valid(), self.membership_stable_from(window.stable_from),
            self.bounded_starts(window), self.old_notifications_expire(window),
            window.gap > 0, window.stable_from + 2 * window.gap <= window.end,
        ensures self.live_rectify_installations_from(window.stable_from + 2 * window.gap),
    {
        let stable_from = window.stable_from;
        let from = stable_from + 2 * window.gap;
        assert forall |at: nat| from <= at && #[trigger] self.rectify_installation_at(at).is_some()
            implies self.trace(at + 1).is_member(self.rectify_installation_at(at).unwrap()) by {
            let candidate = self.rectify_installation_at(at).unwrap();
            assert(self.valid_step_at(at));
            let (id, action, sent) = match (self.actions)(at) {
                SystemAction::Host { id, action, sent, .. } => (id, action, sent),
                _ => {
                    assert(false);
                    arbitrary()
                },
            };
            let before = self.trace(at).host_states;
            self.trace(at + 1).host_states.index(id).rectify_installation_effect(
                &before.index(id), before, action, sent,
            );
            self.same_membership_at(stable_from, stable_from, at);
            let (handled_at, sent_at) = self.pending_rectify_candidate_origin(id, at, candidate);
            assert(self.handles_rectify_send(handled_at, sent_at));
            assert(self.rectify_handling_at(handled_at) == Some((id, candidate, sent_at)));
            if sent_at < stable_from && self.trace(stable_from).is_member(candidate) {
                self.same_membership_at(stable_from, stable_from, at + 1);
            } else if sent_at < stable_from {
                if let SystemAction::Host { action: HostAction::HandlePacket { packet },
                    received_from: Some(origin), .. } = (self.actions)(handled_at)
                {
                    assert(origin == sent_at && packet.rectify_trigger().unwrap().0 == candidate);
                }
                assert(self.handled_notification_from_departed_host(stable_from, handled_at) == Some((id, sent_at)));
                assert(self.trace(at).is_member(id));
                assert(self.trace(stable_from).is_member(id));
                assert(handled_at < stable_from + window.gap);
                let ready = stable_from + window.gap;
                self.same_membership_at(stable_from, stable_from, ready);
                let start = self.stabilization_at_or_after(window, ready, id);
                assert(handled_at < start < from);
                self.stabilization_starts_request(id, start);
                assert(self.trace(start).host_states.index(id).pending_rectify_candidate() == Some(candidate));
                assert(false);
            } else {
                self.rectify_handling_records_trigger(handled_at, sent_at);
                assert(self.valid_step_at(sent_at));
                if let SystemAction::Host { id: sender, action, sent: Some(packet), .. } = (self.actions)(sent_at) {
                    let before_send = self.trace(sent_at).host_states;
                    self.trace(sent_at + 1).host_states.index(sender).sent_rectify_trigger_uses_allocated_id(
                        &before_send.index(sender), before_send, action, packet,
                    );
                    self.same_membership_at(stable_from, sent_at, at + 1);
                }
            }
        }
    }
}

}
