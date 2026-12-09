//! Bounded maintenance on a finite observation window.

use super::{SpecExecution, SystemAction};
use crate::ring::HostID;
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

    /// Every dispatch, including a replay or discard, cites a recent send.
    pub(crate) open spec fn bounded_packet_age(self, max_age: nat) -> bool {
        forall |at: nat, sent: nat| #[trigger] self.dispatches_send(at, sent)
            ==> at <= sent + max_age
    }

    pub(crate) open spec fn bounded_maintenance(self, window: MaintenanceWindow) -> bool {
        window.gap > 0 && self.bounded_starts(window) && self.bounded_dispatch(window)
            && self.bounded_dead_requests(window) && self.bounded_packet_age(window.gap)
    }
}

} // verus!
