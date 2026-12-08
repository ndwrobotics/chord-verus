//! Bounded maintenance on a finite observation window.

use super::{SpecExecution, SystemAction};
use crate::{hosts::HostAction, ring::HostID};
use vstd::prelude::*;

verus! {

pub(crate) ghost struct MaintenanceWindow {
    pub stable_from: nat,
    pub end: nat,
    pub gap: nat,
}

impl SpecExecution {
    /// The recipient of a send whose endpoints are live in the post-send state.
    pub(crate) open spec fn live_send_recipient(self, sent: nat) -> Option<HostID> {
        match (self.actions)(sent).sent_packet() {
            Some(packet) if self.trace(sent + 1).is_member(packet.endpoints().0)
                && self.trace(sent + 1).is_member(packet.endpoints().1) => Some(packet.endpoints().1),
            _ => None,
        }
    }

    /// A live host has a pending request to a peer outside the live set.
    pub(crate) open spec fn has_request_to_dead_peer(self, id: HostID, at: nat) -> bool {
        let state = self.trace(at);
        state.is_member(id) && (state.host_states.index(id).pending_request matches Some((peer, _))
            && !state.is_member(peer))
    }

    /// The live requester no longer has the request that was pending at `from`.
    pub(crate) open spec fn request_retired(self, id: HostID, from: nat, at: nat) -> bool {
        self.trace(at).is_member(id) && self.trace(at).host_states.index(id).pending_request
            != self.trace(from).host_states.index(id).pending_request
    }

    /// The recipient and send edge of a handled notification whose sender is
    /// absent at `stable_from`.
    pub(crate) open spec fn handled_notification_from_departed_host(
        self, stable_from: nat, at: nat,
    ) -> Option<(HostID, nat)> {
        match (self.actions)(at) {
            SystemAction::Host {
                id, action: HostAction::HandlePacket { packet }, received_from: Some(origin), ..
            } if packet.rectify_trigger().is_some()
                && !self.trace(stable_from).is_member(packet.rectify_trigger().unwrap().0) => Some((id, origin)),
            _ => None,
        }
    }

    pub(crate) proof fn handled_notification_recipient_is_live(
        self, stable_from: nat, at: nat,
    )
        requires
            self.valid_step_at(at),
            self.handled_notification_from_departed_host(stable_from, at).is_some(),
        ensures self.trace(at).is_member(
            self.handled_notification_from_departed_host(stable_from, at).unwrap().0,
        ),
    {
        if let SystemAction::Host { id, action: HostAction::HandlePacket { packet }, sent, .. }
            = (self.actions)(at)
        {
            let before = self.trace(at).host_states;
            let after = self.trace(at + 1).host_states;
            assert(after.index(id).step_with_action(
                &before.index(id), before, HostAction::HandlePacket { packet }, sent,
            ));
        }
    }

    /// Windows are half-open in edges. State `end` is observable.
    pub(crate) open spec fn bounded_starts(self, window: MaintenanceWindow) -> bool {
        forall |id: HostID, from: nat| window.stable_from <= from
            && from + window.gap <= window.end && #[trigger] self.trace(from).is_member(id)
            ==> exists |at: nat| from <= at < from + window.gap
                && #[trigger] self.starts_stabilization(id, at)
    }

    pub(crate) open spec fn bounded_dispatch(self, window: MaintenanceWindow) -> bool {
        forall |sent: nat| window.stable_from <= sent && sent + 1 + window.gap <= window.end
            && (#[trigger] self.live_send_recipient(sent)).is_some()
            ==> exists |at: nat| sent < at < sent + 1 + window.gap
                && #[trigger] self.dispatches_send(at, sent)
    }

    /// A request to a dead peer retires within the window. A previously sent
    /// matching reply may retire an old request before its timer fires.
    pub(crate) open spec fn bounded_dead_requests(self, window: MaintenanceWindow) -> bool {
        forall |id: HostID, from: nat| window.stable_from <= from && from + window.gap <= window.end
            && #[trigger] self.has_request_to_dead_peer(id, from)
            ==> exists |at: nat| from < at <= from + window.gap && #[trigger] self.request_retired(id, from, at)
    }

    /// Old notifications from departed senders can no longer start rectification
    /// once the first window has elapsed. Duplicate discards remain permitted.
    pub(crate) open spec fn old_notifications_expire(self, window: MaintenanceWindow) -> bool {
        forall |at: nat| window.stable_from + window.gap <= at
            && (#[trigger] self.handled_notification_from_departed_host(window.stable_from, at)).is_some()
            ==> window.stable_from <= self.handled_notification_from_departed_host(window.stable_from, at).unwrap().1
    }

    pub(crate) open spec fn bounded_maintenance(self, window: MaintenanceWindow) -> bool {
        window.gap > 0 && self.bounded_starts(window) && self.bounded_dispatch(window)
            && self.bounded_dead_requests(window) && self.old_notifications_expire(window)
    }
}

} // verus!
