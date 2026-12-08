//! Bounded delivery and recurring stabilization in logical protocol edges.

use super::{
    membership::protocol_convergence_after_losses_stop, protocol_convergence, stabilization_steps,
    MaintenanceWindow, SpecExecution, SystemAction,
};
use crate::{hosts::HostAction, ring::HostID};
use vstd::prelude::*;

verus! {

/// Positive logical bounds, measured in protocol edges. A stutter consumes an edge.
pub(crate) ghost struct SynchronousBounds {
    pub max_delivery_delay: nat,
    pub stabilization_period: nat,
}

impl SynchronousBounds {
    pub(crate) open spec fn gap(self) -> nat {
        if self.max_delivery_delay >= self.stabilization_period {
            self.max_delivery_delay
        } else {
            self.stabilization_period
        }
    }
}

impl SpecExecution {
    pub(crate) open spec fn live_through(self, id: HostID, from: nat, through: nat) -> bool {
        forall |at: nat| from <= at <= through ==> #[trigger] self.trace(at).is_member(id)
    }

    /// Service deadlines within the observed edges [0, end). Each send whose
    /// endpoints stay live until its deadline must be dispatched, and every
    /// continuously live member must start stabilization within each period.
    pub(crate) open spec fn bounded_synchronous_service(
        self, bounds: SynchronousBounds, end: nat,
    ) -> bool {
        bounds.max_delivery_delay > 0 && bounds.stabilization_period > 0
            && (forall |sent_at: nat| sent_at + bounds.max_delivery_delay < end
                ==> match #[trigger] (self.actions)(sent_at).sent_packet() {
                    Some(packet) => {
                        let (src, dst) = packet.endpoints();
                        let deadline = sent_at + bounds.max_delivery_delay;
                        self.live_through(src, sent_at + 1, deadline)
                            && self.live_through(dst, sent_at + 1, deadline)
                            ==> exists |at: nat| sent_at < at <= deadline
                                && #[trigger] self.dispatches_send(at, sent_at)
                    },
                    None => true,
                })
            && (forall |id: HostID, from: nat| from + bounds.stabilization_period <= end
                && #[trigger] self.live_through(id, from, (from + bounds.stabilization_period - 1) as nat)
                ==> exists |at: nat| from <= at < from + bounds.stabilization_period
                    && #[trigger] self.starts_stabilization(id, at))
    }

    /// Every effective packet delivery is within its age limit. This applies
    /// to repeated handling and sends that predate stable membership.
    /// A repeated delivery that the receiver discards has no age requirement.
    pub(crate) open spec fn handled_packets_are_timely(self, max_age: nat) -> bool {
        forall |at: nat| #[trigger] (self.actions)(at) matches SystemAction::Host {
            action: HostAction::HandlePacket { .. }, received_from: Some(origin), ..
        } ==> at <= origin + max_age
    }

    proof fn stable_member_lives_through(self, stable_from: nat, id: HostID, from: nat, through: nat)
        requires
            self.membership_stable_from(stable_from),
            stable_from <= from <= through,
            self.trace(from).is_member(id),
        ensures self.live_through(id, from, through),
    {
        assert forall |at: nat| from <= at <= through
            implies #[trigger] self.trace(at).is_member(id) by {
            self.same_membership_at(stable_from, from, at);
        };
    }

    proof fn stabilization_starts_idle(self, id: HostID, at: nat)
        requires self.valid_step_at(at), self.starts_stabilization(id, at),
        ensures self.trace(at).host_states.index(id).pending_request.is_none(),
    {
        let label = (self.actions)(at);
        let before = self.trace(at);
        let after = self.trace(at + 1);
        match label {
            SystemAction::Host { id: actor, action, sent, .. } => {
                assert(actor == id && action is StartStabilize);
                assert(after.host_states.index(id).step_with_action(
                    &before.host_states.index(id), before.host_states, action, sent,
                ));
                assert(before.host_states.index(id).stabilize_from_successor_req()
                    == Some((after.host_states.index(id), sent)));
            },
            _ => assert(false),
        }
    }

    proof fn synchronous_service_supplies_starts_and_dispatch(
        self, bounds: SynchronousBounds, window: MaintenanceWindow,
    )
        requires
            self.bounded_synchronous_service(bounds, window.end),
            self.membership_stable_from(window.stable_from),
            window.gap == bounds.gap(),
        ensures self.bounded_starts(window), self.bounded_dispatch(window),
    {
        assert(self.bounded_starts(window)) by {
            assert forall |id: HostID, from: nat| window.stable_from <= from
                && from + window.gap <= window.end && #[trigger] self.trace(from).is_member(id)
                implies (exists |at: nat| from <= at < from + window.gap
                    && #[trigger] self.starts_stabilization(id, at)) by {
                let through = (from + bounds.stabilization_period - 1) as nat;
                self.stable_member_lives_through(window.stable_from, id, from, through);
                let at = choose |at: nat| from <= at < from + bounds.stabilization_period
                    && #[trigger] self.starts_stabilization(id, at);
                assert(at < from + window.gap);
            };
        };
        assert(self.bounded_dispatch(window)) by {
            assert forall |sent: nat| window.stable_from <= sent && sent + 1 + window.gap <= window.end
                && (#[trigger] self.live_send_recipient(sent)).is_some()
                implies (exists |at: nat| sent < at < sent + 1 + window.gap
                    && #[trigger] self.dispatches_send(at, sent)) by {
                let packet = (self.actions)(sent).sent_packet().unwrap();
                let (src, dst) = packet.endpoints();
                let deadline = sent + bounds.max_delivery_delay;
                assert(self.trace(sent + 1).is_member(src) && self.trace(sent + 1).is_member(dst));
                self.stable_member_lives_through(window.stable_from, src, sent + 1, deadline);
                self.stable_member_lives_through(window.stable_from, dst, sent + 1, deadline);
                let at = choose |at: nat| sent < at <= deadline
                    && #[trigger] self.dispatches_send(at, sent);
                assert(at < sent + 1 + window.gap);
            };
        };
    }

    proof fn bounded_starts_retire_dead_requests(self, window: MaintenanceWindow)
        requires
            self.is_valid(), self.membership_stable_from(window.stable_from),
            self.bounded_starts(window),
        ensures self.bounded_dead_requests(window),
    {
        assert forall |id: HostID, from: nat| window.stable_from <= from
            && from + window.gap <= window.end && #[trigger] self.has_request_to_dead_peer(id, from)
            implies (exists |at: nat| from < at <= from + window.gap
                && #[trigger] self.request_retired(id, from, at)) by {
            assert(self.trace(from).is_member(id));
            assert(self.trace(from).host_states.index(id).pending_request.is_some());
            let at = choose |at: nat| from <= at < from + window.gap
                && #[trigger] self.starts_stabilization(id, at);
            self.stabilization_starts_idle(id, at);
            assert(from < at);
            self.same_membership_at(window.stable_from, from, at);
            assert(self.request_retired(id, from, at));
        };
    }

    pub(crate) open spec fn synchronous_window(
        self, bounds: SynchronousBounds, stable_from: nat,
    ) -> MaintenanceWindow {
        MaintenanceWindow {
            stable_from,
            end: stable_from + stabilization_steps(
                self.trace(stable_from).live_members().len(), bounds.gap(),
            ),
            gap: bounds.gap(),
        }
    }

    proof fn synchronous_schedule_supplies_maintenance(
        self, bounds: SynchronousBounds, window: MaintenanceWindow,
    )
        requires
            self.is_valid(),
            self.bounded_synchronous_service(bounds, window.end),
            self.handled_packets_are_timely(bounds.max_delivery_delay),
            self.membership_stable_from(window.stable_from),
            window.gap == bounds.gap(),
        ensures self.bounded_maintenance(window),
    {
        self.synchronous_service_supplies_starts_and_dispatch(bounds, window);
        self.bounded_starts_retire_dead_requests(window);
        assert(self.old_notifications_expire(window)) by {
            assert forall |at: nat| window.stable_from + window.gap <= at
                && (#[trigger] self.handled_notification_from_departed_host(window.stable_from, at)).is_some()
                implies window.stable_from
                    <= self.handled_notification_from_departed_host(window.stable_from, at).unwrap().1 by {
                let origin = self.handled_notification_from_departed_host(window.stable_from, at).unwrap().1;
                assert(at <= origin + bounds.max_delivery_delay);
            };
        };
    }
}

pub(crate) proof fn synchronous_protocol_convergence(
    execution: SpecExecution, bounds: SynchronousBounds, stable_from: nat,
) -> (finished: nat)
    requires
        execution.is_valid(),
        execution.membership_stable_from(stable_from),
        execution.bounded_synchronous_service(bounds, execution.synchronous_window(bounds, stable_from).end),
        execution.handled_packets_are_timely(bounds.max_delivery_delay),
    ensures
        stable_from <= finished <= execution.synchronous_window(bounds, stable_from).end,
        execution.ideal_from(finished),
{
    let window = execution.synchronous_window(bounds, stable_from);
    execution.synchronous_schedule_supplies_maintenance(bounds, window);
    protocol_convergence(execution, window)
}

/// The last membership loss may be followed by arbitrarily late joins.
/// The deadline is measured from the stable suffix found by the proof.
pub(crate) proof fn synchronous_convergence_after_losses_stop(
    execution: SpecExecution, bounds: SynchronousBounds, no_losses_from: nat,
) -> (result: (nat, nat))
    requires
        execution.is_valid(), execution.no_membership_loss_from(no_losses_from),
        forall |end: nat| #[trigger] execution.bounded_synchronous_service(bounds, end),
        execution.handled_packets_are_timely(bounds.max_delivery_delay),
    ensures ({
        let (stable_from, finished) = result;
        no_losses_from <= stable_from <= finished
            && execution.membership_stable_from(stable_from)
            && finished <= execution.synchronous_window(bounds, stable_from).end
            && execution.ideal_from(finished)
    }),
{
    assert forall |stable_from: nat| #[trigger] execution.membership_stable_from(stable_from)
        implies execution.bounded_maintenance(execution.synchronous_window(bounds, stable_from)) by {
        execution.synchronous_schedule_supplies_maintenance(
            bounds, execution.synchronous_window(bounds, stable_from),
        );
    };
    protocol_convergence_after_losses_stop(execution, bounds.gap(), no_losses_from)
}

} // verus!
