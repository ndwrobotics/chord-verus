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
    /// Windows are half-open in edges. State `end` is observable.
    pub(crate) open spec fn bounded_starts(self, window: MaintenanceWindow) -> bool {
        forall |id: HostID, from: nat| window.stable_from <= from
            && from + window.gap <= window.end && #[trigger] self.trace(from).is_member(id)
            ==> exists |at: nat| from <= at < from + window.gap
                && #[trigger] self.starts_stabilization(id, at)
    }

    pub(crate) open spec fn bounded_dispatch(self, window: MaintenanceWindow) -> bool {
        forall |sent: nat| window.stable_from <= sent && sent + 1 + window.gap <= window.end
            && (#[trigger] (self.actions)(sent).sent_packet() matches Some(packet)
                && self.trace(sent + 1).is_member(packet.endpoints().0)
                && self.trace(sent + 1).is_member(packet.endpoints().1))
            ==> exists |at: nat| sent < at < sent + 1 + window.gap
                && #[trigger] self.dispatches_send(at, sent)
    }

    /// A request to a dead peer retires within the window. A previously sent
    /// matching reply may retire an old request before its timer fires.
    pub(crate) open spec fn bounded_dead_requests(self, window: MaintenanceWindow) -> bool {
        forall |id: HostID, from: nat| window.stable_from <= from && from + window.gap <= window.end
            && #[trigger] self.trace(from).is_member(id)
            && (self.trace(from).host_states.index(id).pending_request matches Some((peer, _))
                && !self.trace(from).is_member(peer))
            ==> exists |at: nat| from < at <= from + window.gap && self.trace(at).is_member(id)
                && #[trigger] self.trace(at).host_states.index(id).pending_request
                    != self.trace(from).host_states.index(id).pending_request
    }

    /// Old notifications from departed senders can no longer start rectification
    /// once the first window has elapsed. Duplicate discards remain permitted.
    pub(crate) open spec fn old_notifications_expire(self, window: MaintenanceWindow) -> bool {
        forall |at: nat| match #[trigger] (self.actions)(at) {
            SystemAction::Host {
                action: HostAction::HandlePacket { packet }, received_from: Some(origin), ..
            } => window.stable_from + window.gap <= at && packet.rectify_trigger().is_some()
                && !self.trace(window.stable_from).is_member(packet.rectify_trigger().unwrap().0)
                ==> window.stable_from <= origin,
            _ => true,
        }
    }

    pub(crate) open spec fn bounded_maintenance(self, window: MaintenanceWindow) -> bool {
        window.gap > 0 && self.bounded_starts(window) && self.bounded_dispatch(window)
            && self.bounded_dead_requests(window) && self.old_notifications_expire(window)
    }
}

} // verus!
