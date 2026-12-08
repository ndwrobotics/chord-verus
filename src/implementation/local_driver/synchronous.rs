//! Synchronous guarantees for the recorded in-memory driver calls.

use super::LocalDriver;
use crate::system::convergence::synchronous::{synchronous_protocol_convergence, SynchronousBounds};
use vstd::prelude::*;

verus! {

impl LocalDriver {
    /// Apply a logical schedule to the actual recorded calls. Ghost padding
    /// adds only stutters after the observation horizon.
    pub(crate) proof fn synchronous_stabilize_within_deadline(
        &self, bounds: SynchronousBounds, stable_from: nat,
    ) -> (finished: nat)
        requires
            self.valid_trace(), self.execution().starts_from_bootstrap(),
            self.stable_membership(stable_from),
            ({
                let trace = self.padded_protocol();
                let end = trace.synchronous_window(bounds, stable_from).end;
                end <= self.actions().len() && trace.bounded_synchronous_service(bounds, end)
            }),
            self.padded_protocol().handled_packets_are_timely(bounds.max_delivery_delay),
        ensures
            stable_from <= finished <= self.padded_protocol().synchronous_window(bounds, stable_from).end,
            forall |t: nat| finished <= t <= self.actions().len()
                ==> #[trigger] self.snapshots()[t as int].model().is_ideal(),
            self.model().is_ideal(),
            self.has_valid_registered_keys(),
    {
        let execution = self.refine_with_invariant();
        self.padded_membership_stays_stable(stable_from);
        let finished = synchronous_protocol_convergence(execution, bounds, stable_from);
        assert forall |t: nat| finished <= t <= self.actions().len()
            implies #[trigger] self.snapshots()[t as int].model().is_ideal() by {
            execution.ideal_at(t, finished);
        };
        let end = self.actions().len();
        assert(self.snapshots()[end as int] == self.snapshot());
        execution.invariant_holds_at(end);
        finished
    }
}

} // verus!
