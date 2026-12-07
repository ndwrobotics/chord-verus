//! Local clock bounds and their projection to a global maintenance window.

use super::LocalDriver;
use crate::{
    hosts::HostAction,
    ring::HostID,
    system::{
        convergence::{protocol_convergence, stabilization_steps, MaintenanceWindow},
        SpecExecution, SystemAction,
    },
};
use vstd::prelude::*;

verus! {

pub(crate) ghost struct LocalTiming {
    pub stable_from: nat,
    pub host_steps: nat,
    pub skew: nat,
}

impl LocalDriver {
    spec fn host_clock(&self, id: HostID, at: nat) -> nat
        decreases at,
    {
        if at == 0 {
            0
        } else {
            let edge = (at - 1) as nat;
            self.host_clock(id, edge) + if self.call_hosts()[edge as int] == id { 1nat } else { 0nat }
        }
    }

    pub(crate) open spec fn stable_membership(&self, from: nat) -> bool {
        let execution = self.padded_protocol();
        forall |t: nat| from <= t < self.actions().len()
            ==> !#[trigger] execution.is_join(t) && !execution.is_fail(t)
    }

    proof fn padded_membership_stays_stable(&self, from: nat)
        requires self.valid_trace(), self.stable_membership(from),
        ensures self.padded_protocol().membership_stable_from(from),
    {
        let execution = self.padded_protocol();
        let end = self.actions().len();
        assert(execution.trace(end) == self.model());
        assert forall |t: nat| from <= t implies !#[trigger] execution.is_join(t) && !execution.is_fail(t) by {
            if end <= t {
                assert(execution.trace(t) == execution.trace(t + 1));
            }
        };
    }

    pub(crate) open spec fn schedule_span(&self, timing: LocalTiming) -> nat {
        self.padded_protocol().trace(timing.stable_from).live_members().len() * timing.skew
    }

    pub(crate) open spec fn maintenance_window(&self, timing: LocalTiming) -> MaintenanceWindow {
        MaintenanceWindow {
            stable_from: timing.stable_from,
            end: self.actions().len(),
            gap: self.schedule_span(timing) * timing.host_steps,
        }
    }

    /// A sliding-window speed bound. Each stable host gets a call in each
    /// block of N × skew calls, compared with N under round-robin scheduling.
    /// Calls to other hosts, failed calls and no-ops count toward the block.
    pub(crate) open spec fn bounded_schedule(&self, timing: LocalTiming) -> bool {
        let execution = self.padded_protocol();
        let span = self.schedule_span(timing);
        forall |id: HostID, from: nat| timing.stable_from <= from
            && from + span <= self.actions().len() && #[trigger] execution.trace(from).is_member(id)
            ==> exists |at: nat| from <= at < from + span && #[trigger] self.call_hosts()[at as int] == id
    }

    spec fn host_budget_elapsed(&self, timing: LocalTiming, id: HostID, from: nat, until: nat) -> bool {
        self.host_clock(id, from) + timing.host_steps <= self.host_clock(id, until)
    }

    pub(crate) closed spec fn local_starts(&self, timing: LocalTiming) -> bool {
        let execution = self.padded_protocol();
        forall |id: HostID, from: nat, until: nat| timing.stable_from <= from <= until <= self.actions().len()
            && #[trigger] self.host_budget_elapsed(timing, id, from, until)
            && execution.trace(from).is_member(id)
            ==> exists |at: nat| from <= at < until && #[trigger] execution.starts_stabilization(id, at)
    }

    pub(crate) closed spec fn local_dispatch(&self, timing: LocalTiming) -> bool {
        let execution = self.padded_protocol();
        forall |sent: nat, until: nat|
            #![trigger self.host_budget_elapsed(timing, (execution.actions)(sent).sent_packet().unwrap().endpoints().1, sent + 1, until)]
            timing.stable_from <= sent && sent + 1 <= until <= self.actions().len()
            && ((execution.actions)(sent).sent_packet() matches Some(packet)
                && execution.trace(sent + 1).is_member(packet.endpoints().0)
                && execution.trace(sent + 1).is_member(packet.endpoints().1)
                && self.host_budget_elapsed(timing, packet.endpoints().1, sent + 1, until))
            ==> exists |at: nat| sent < at < until && #[trigger] execution.dispatches_send(at, sent)
    }

    pub(crate) closed spec fn local_dead_requests(&self, timing: LocalTiming) -> bool {
        let execution = self.padded_protocol();
        forall |id: HostID, from: nat, until: nat| timing.stable_from <= from <= until <= self.actions().len()
            && #[trigger] self.host_budget_elapsed(timing, id, from, until) && execution.trace(from).is_member(id)
            && (execution.trace(from).host_states.index(id).pending_request matches Some((peer, _))
                && !execution.trace(from).is_member(peer))
            ==> exists |at: nat| from < at <= until && execution.trace(at).is_member(id)
                && #[trigger] execution.trace(at).host_states.index(id).pending_request
                    != execution.trace(from).host_states.index(id).pending_request
    }

    pub(crate) closed spec fn local_notification_expiry(&self, timing: LocalTiming) -> bool {
        let execution = self.padded_protocol();
        forall |at: nat| match #[trigger] (execution.actions)(at) {
            SystemAction::Host {
                id, action: HostAction::HandlePacket { packet }, received_from: Some(origin), ..
            } => timing.stable_from <= at < self.actions().len()
                && packet.rectify_trigger().is_some()
                && !execution.trace(timing.stable_from).is_member(packet.rectify_trigger().unwrap().0)
                && self.host_budget_elapsed(timing, id, timing.stable_from, at)
                ==> timing.stable_from <= origin,
            _ => true,
        }
    }

    proof fn host_clock_growth(&self, id: HostID, from: nat, until: nat)
        requires from <= until,
        ensures self.host_clock(id, from) <= self.host_clock(id, until),
        decreases until - from,
    {
        if from < until {
            self.host_clock_growth(id, from, (until - 1) as nat);
        }
    }

    proof fn scheduled_host_advances(&self, timing: LocalTiming, id: HostID, from: nat, steps: nat)
        requires
            self.valid_trace(), self.bounded_schedule(timing),
            self.padded_protocol().membership_stable_from(timing.stable_from),
            timing.stable_from <= from, self.padded_protocol().trace(from).is_member(id),
            from + self.schedule_span(timing) * steps <= self.actions().len(),
        ensures self.host_clock(id, from) + steps
            <= self.host_clock(id, from + self.schedule_span(timing) * steps),
        decreases steps,
    {
        let span = self.schedule_span(timing);
        let until = from + span * steps;
        if steps > 0 {
            let prev = (steps - 1) as nat;
            assert(span * steps == span * prev + span) by (nonlinear_arith) requires steps == prev + 1;
            self.scheduled_host_advances(timing, id, from, prev);
            let block = from + span * prev;
            assert(block + span == until);
            self.padded_protocol().same_membership_at(timing.stable_from, from, block);
            assert(self.padded_protocol().trace(block).is_member(id));
            let at = choose |at: nat| block <= at < block + span && #[trigger] self.call_hosts()[at as int] == id;
            self.host_clock_growth(id, block, at);
            assert(self.host_clock(id, at + 1) == self.host_clock(id, at) + 1);
            self.host_clock_growth(id, at + 1, block + span);
            assert(self.host_clock(id, from) + steps <= self.host_clock(id, until));
        } else {
            assert(span * steps == 0) by (nonlinear_arith) requires steps == 0;
        }
    }

    proof fn local_deadlines_imply_global(&self, timing: LocalTiming, execution: SpecExecution)
        requires
            self.valid_trace(), execution == self.padded_protocol(),
            execution.is_valid(), execution.membership_stable_from(timing.stable_from),
            self.maintenance_window(timing).gap > 0,
            self.bounded_schedule(timing), self.local_starts(timing),
            self.local_dispatch(timing), self.local_dead_requests(timing), self.local_notification_expiry(timing),
        ensures execution.bounded_maintenance(self.maintenance_window(timing)),
    {
        let window = self.maintenance_window(timing);
        assert(execution.bounded_starts(window)) by {
            assert forall |id: HostID, from: nat| window.stable_from <= from
                && from + window.gap <= window.end && #[trigger] execution.trace(from).is_member(id)
                implies (exists |at: nat| from <= at < from + window.gap
                    && #[trigger] execution.starts_stabilization(id, at)) by {
                self.scheduled_host_advances(timing, id, from, timing.host_steps);
                assert(self.host_budget_elapsed(timing, id, from, from + window.gap));
            };
        };
        assert(execution.bounded_dispatch(window)) by {
            assert forall |sent: nat| window.stable_from <= sent && sent + 1 + window.gap <= window.end
                && (#[trigger] (execution.actions)(sent).sent_packet() matches Some(packet)
                    && execution.trace(sent + 1).is_member(packet.endpoints().0)
                    && execution.trace(sent + 1).is_member(packet.endpoints().1))
                implies (exists |at: nat| sent < at < sent + 1 + window.gap
                    && #[trigger] execution.dispatches_send(at, sent)) by {
                let packet = (execution.actions)(sent).sent_packet().unwrap();
                self.scheduled_host_advances(timing, packet.endpoints().1, sent + 1, timing.host_steps);
                assert(self.host_budget_elapsed(timing, packet.endpoints().1, sent + 1, sent + 1 + window.gap));
            };
        };
        assert(execution.bounded_dead_requests(window)) by {
            assert forall |id: HostID, from: nat| window.stable_from <= from && from + window.gap <= window.end
                && #[trigger] execution.trace(from).is_member(id)
                && (execution.trace(from).host_states.index(id).pending_request matches Some((peer, _))
                    && !execution.trace(from).is_member(peer))
                implies (exists |at: nat| from < at <= from + window.gap && execution.trace(at).is_member(id)
                    && #[trigger] execution.trace(at).host_states.index(id).pending_request
                        != execution.trace(from).host_states.index(id).pending_request) by {
                self.scheduled_host_advances(timing, id, from, timing.host_steps);
                assert(self.host_budget_elapsed(timing, id, from, from + window.gap));
            };
        };
        assert(execution.old_notifications_expire(window)) by {
            assert forall |at: nat| match #[trigger] (execution.actions)(at) {
                SystemAction::Host {
                    action: HostAction::HandlePacket { packet }, received_from: Some(origin), ..
                } => window.stable_from + window.gap <= at && packet.rectify_trigger().is_some()
                    && !execution.trace(window.stable_from).is_member(packet.rectify_trigger().unwrap().0)
                    ==> window.stable_from <= origin,
                _ => true,
            } by {
                if let SystemAction::Host {
                    id, action: HostAction::HandlePacket { packet }, received_from: Some(_), ..
                } = (execution.actions)(at) {
                    if window.stable_from + window.gap <= at && packet.rectify_trigger().is_some() {
                        assert(at < window.end);
                        assert(self.execution().conforms_at(at));
                        assert(execution.trace(at).is_member(id));
                        execution.same_membership_at(window.stable_from, window.stable_from, at);
                        assert(execution.trace(window.stable_from).is_member(id));
                        self.scheduled_host_advances(timing, id, window.stable_from, timing.host_steps);
                        self.host_clock_growth(id, window.stable_from + window.gap, at);
                        assert(self.host_budget_elapsed(timing, id, window.stable_from, at));
                    }
                }
            };
        };
    }

    pub(crate) open spec fn stabilization_deadline(&self, timing: LocalTiming) -> nat {
        timing.stable_from + stabilization_steps(
            self.padded_protocol().trace(timing.stable_from).live_members().len(),
            self.maintenance_window(timing).gap,
        )
    }

    /// This is a finite-trace theorem about calls to the executable driver.
    pub(crate) proof fn stabilize_within_deadline(&self, timing: LocalTiming) -> (finished: nat)
        requires
            self.valid_trace(), self.execution().starts_from_bootstrap(), self.trace_preserves_ring(),
            self.stable_membership(timing.stable_from),
            self.maintenance_window(timing).gap > 0, self.stabilization_deadline(timing) <= self.actions().len(),
            self.bounded_schedule(timing), self.local_starts(timing),
            self.local_dispatch(timing), self.local_dead_requests(timing), self.local_notification_expiry(timing),
        ensures
            timing.stable_from <= finished <= self.stabilization_deadline(timing),
            forall |t: nat| finished <= t <= self.actions().len()
                ==> #[trigger] self.snapshots()[t as int].model().is_ideal(),
            self.model().is_ideal(),
    {
        let execution = self.refine_with_invariant();
        self.padded_membership_stays_stable(timing.stable_from);
        self.local_deadlines_imply_global(timing, execution);
        let finished = protocol_convergence(execution, self.maintenance_window(timing));
        assert forall |t: nat| finished <= t <= self.actions().len()
            implies #[trigger] self.snapshots()[t as int].model().is_ideal() by {
            execution.ideal_at(t, finished);
        };
        assert(self.snapshots()[self.actions().len() as int] == self.snapshot());
        finished
    }
}

} // verus!
