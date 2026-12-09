//! Rectification progress and liveness of installed predecessors.
//!
//! A notification can outlive its sender. The packet-age bound prevents old
//! notifications from starting rectification after the first maintenance window.
//! A stabilization start in the second window witnesses that any such pending
//! query has retired.
//!
//! An installation after those windows traces back to a trigger from a live
//! member. This covers installations on replies and on predecessor timeouts.

use super::{MaintenanceWindow, SpecExecution, SystemAction};
use crate::{
    hosts::{HostAction, Packet},
    ring::HostID,
};
use vstd::prelude::*;

verus! {

impl SpecExecution {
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
            _ => {
                assert(action is DiscardStaleReply);
                assert(action.received_packet() == Some(packet));
                new.stale_reply_is_not_rectify_trigger(&old, before, packet, sent);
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

    proof fn rectify_handling_has_send_origin(self, at: nat, sent_at: nat)
        requires self.is_valid(), self.handles_rectify_send(at, sent_at),
        ensures
            sent_at < at,
            (self.actions)(sent_at).sent_packet() matches Some(packet)
                && (packet.rectify_trigger() matches Some(trigger) && {
                let recipient = packet.endpoints().1;
                self.rectify_handling_at(at) == Some((recipient, trigger.0, sent_at))
                    && self.trace(at).host_states.contains_key(recipient)
                    && self.trace(at + 1).host_states.contains_key(recipient)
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
            self.bounded_starts(window), self.bounded_packet_age(window.gap),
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
                assert(self.dispatches_send(handled_at, sent_at));
                assert(handled_at <= sent_at + window.gap);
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
                self.rectify_handling_has_send_origin(handled_at, sent_at);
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
