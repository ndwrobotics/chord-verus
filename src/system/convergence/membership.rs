//! Fairness of completed scheduler rounds in an execution that may change membership.

use super::{protocol_convergence, SpecExecution};
use crate::{
    hosts::HostAction,
    ring::HostID,
    system::{FiniteExecution, SystemAction},
};
use vstd::prelude::*;

verus! {

impl SpecExecution {
    /// The scheduler finished a round starting at or after the requested edge.
    /// The prefix retains the earlier sends even if membership changed since then.
    spec fn agrees_with_maintenance_prefix(self, trace: FiniteExecution, from: nat, round_start: nat) -> bool {
        trace.is_valid()
            && trace.serves_live_sends(0, trace.actions.len())
            && from <= round_start < trace.actions.len()
            && trace.starts_members_in(round_start, trace.actions.len())
            && (forall |t: nat| t < trace.states.len() ==> #[trigger] self.trace(t) == trace.states[t as int])
            && (forall |t: nat| t < trace.actions.len() ==> #[trigger] (self.actions)(t) == trace.actions[t as int])
    }

    /// Continue completing rounds of the same execution with sufficient capacity.
    /// Once membership stops changing, the execution satisfies Chord convergence.
    proof fn converges_after_membership_stabilizes(
        self, stable_from: nat, prefixes: spec_fn(nat) -> FiniteExecution, starts: spec_fn(nat) -> nat,
    )
        requires
            self.membership_stable_from(stable_from),
            forall |from: nat| #[trigger] self.agrees_with_maintenance_prefix(prefixes(from), from, starts(from)),
        ensures self.is_fair(), self.eventually_ideal(),
    {
        assert(self.agrees_with_maintenance_prefix(prefixes(0), 0, starts(0)));
        assert(self.trace(0).init());
        assert forall |t: nat| #[trigger] self.valid_step_at(t)
            && (!self.is_join(t) ==> self.trace(t + 1).next_non_join_with_current_replies(self.trace(t))) by {
            let trace = prefixes(t);
            assert(self.agrees_with_maintenance_prefix(trace, t, starts(t)));
            assert(trace.valid_edge(t));
            let before = self.trace(t);
            let after = self.trace(t + 1);
            let label = (self.actions)(t);
            if let SystemAction::Host { received_from: Some(origin), .. } = label {
                assert(origin < t);
                assert((self.actions)(origin) == trace.actions[origin as int]);
            }
            if let SystemAction::Host { id, action: HostAction::Join { .. }, .. } = label {
                assert(!before.is_member(id) && after.is_member(id));
                assert(self.is_join(t));
            }
        };
        assert forall |t: nat| !#[trigger] self.is_join(t) implies
            self.trace(t + 1).next_non_join_with_current_replies(self.trace(t)) by {
            assert(self.valid_step_at(t));
        };
        assert forall |sent: nat| #[trigger] (self.actions)(sent).sent_packet() matches Some(packet)
            && self.remains_live_from(packet.src, sent + 1)
            && self.remains_live_from(packet.dst, sent + 1)
            implies self.dispatches_send(sent + 1, sent) by {
            let trace = prefixes(sent);
            let packet = (self.actions)(sent).sent_packet().unwrap();
            assert(self.agrees_with_maintenance_prefix(trace, sent, starts(sent)));
            assert(self.trace(sent + 1).is_member(packet.dst));
            assert(trace.states[(sent + 1) as int] == self.trace(sent + 1));
            assert(trace.actions[sent as int].sent_packet() == Some(packet));
            assert((self.actions)(sent + 1) == trace.actions[(sent + 1) as int]);
        };
        assert(self.packets_eventually_dispatched());
        assert forall |id: HostID, start: nat| #[trigger] self.remains_live_from(id, start)
            implies exists |edge: nat| start <= edge && #[trigger] self.starts_stabilization(id, edge) by {
            let trace = prefixes(start);
            let round_start = starts(start);
            assert(self.agrees_with_maintenance_prefix(trace, start, round_start));
            assert(self.trace(round_start).is_member(id));
            assert(trace.states[round_start as int].is_member(id));
            let edge = choose |edge: int| round_start <= edge < trace.actions.len()
                && #[trigger] trace.actions[edge].starts_stabilization(id);
            assert(self.starts_stabilization(id, edge as nat));
        };
        protocol_convergence(self, stable_from);
    }
}

}
