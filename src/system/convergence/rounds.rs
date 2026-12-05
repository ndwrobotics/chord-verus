//! Lifts finite progress certificates to the premises for convergence.

use super::{protocol_convergence, SpecExecution};
use crate::{ring::HostID, system::CompletedRounds};
use vstd::prelude::*;

verus! {

impl SpecExecution {
    spec fn agrees_with_rounds(self, prefix: CompletedRounds, rounds: nat) -> bool {
        prefix.certifies(rounds)
            && (forall |t: nat| t < prefix.trace.states.len() ==>
                #[trigger] self.trace(t) == prefix.trace.states[t as int])
            && (forall |edge: nat| edge < prefix.trace.actions.len() ==>
                #[trigger] (self.actions)(edge) == prefix.trace.actions[edge as int])
    }

    proof fn rounds_supply_convergence_premises(
        self, prefixes: spec_fn(nat) -> CompletedRounds,
    )
        requires forall |rounds: nat| #[trigger] self.agrees_with_rounds(prefixes(rounds), rounds),
        ensures
            self.is_valid(), self.membership_stable_from(0),
            self.invariant_preservation_assumptions(), self.is_fair(),
    {
        assert(self.agrees_with_rounds(prefixes(0), 0));
        assert(self.trace(0).init());
        assert forall |edge: nat| #[trigger] self.valid_step_at(edge)
            && !self.is_join(edge) && !self.is_fail(edge)
            && self.trace(edge + 1).next_non_join_with_current_replies(self.trace(edge)) by {
            let rounds = edge + 1;
            let prefix = prefixes(rounds);
            assert(self.agrees_with_rounds(prefix, rounds));
            assert(rounds <= prefix.boundaries[rounds as int] == prefix.trace.actions.len());
            assert(prefix.trace.valid_edge(edge));
            let label = (self.actions)(edge);
            if let crate::system::SystemAction::Host { received_from: Some(origin), .. } = label {
                assert(origin < edge);
                assert((self.actions)(origin) == prefix.trace.actions[origin as int]);
            }
            let before = self.trace(edge);
            let after = self.trace(edge + 1);
            assert(before.same_membership(prefix.trace.states[0]));
            assert(after.same_membership(prefix.trace.states[0]));
            assert forall |id: HostID| #[trigger] after.is_member(id) == before.is_member(id) by {
                assert(before.is_member(id) == prefix.trace.states[0].is_member(id));
            };
            if let crate::system::SystemAction::Host { id, action: crate::hosts::HostAction::Join { .. }, .. } = label {
                assert(!before.is_member(id) && after.is_member(id));
                assert(false);
            }
        };
        assert forall |edge: nat| !#[trigger] self.is_join(edge) && !self.is_fail(edge) by {
            assert(self.valid_step_at(edge));
        };
        assert forall |edge: nat| !#[trigger] self.is_join(edge) implies
            self.trace(edge + 1).next_non_join_with_current_replies(self.trace(edge)) by {
            assert(self.valid_step_at(edge));
        };
        assert forall |sent: nat|
            #[trigger] (self.actions)(sent).sent_packet() matches Some(packet)
            && self.remains_live_from(packet.src, sent + 1)
            && self.remains_live_from(packet.dst, sent + 1)
            implies self.dispatches_send(sent + 1, sent) by {
            let packet = (self.actions)(sent).sent_packet().unwrap();
            let rounds = sent + 1;
            let prefix = prefixes(rounds);
            assert(self.agrees_with_rounds(prefix, rounds));
            assert(rounds <= prefix.boundaries[rounds as int] == prefix.trace.actions.len());
            assert(self.trace(sent + 1).is_member(packet.dst));
            assert(prefix.trace.states[(sent + 1) as int].same_membership(prefix.trace.states[0]));
            assert(prefix.trace.states[0].is_member(packet.dst));
            assert(prefix.trace.actions[sent as int].sent_packet() == Some(packet));
            assert((self.actions)(sent + 1) == prefix.trace.actions[(sent + 1) as int]);
        };
        assert(self.packets_eventually_dispatched());
        assert forall |id: HostID, start: nat| #[trigger] self.remains_live_from(id, start)
            implies exists |edge: nat| start <= edge && #[trigger] self.starts_stabilization(id, edge) by {
            let rounds = start + 1;
            let prefix = prefixes(rounds);
            assert(self.agrees_with_rounds(prefix, rounds));
            assert(rounds <= prefix.boundaries[rounds as int] == prefix.trace.actions.len());
            assert(self.trace(start).is_member(id));
            assert(prefix.trace.states[start as int].same_membership(prefix.trace.states[0]));
            assert(prefix.trace.states[0].is_member(id));
            assert(prefix.starts_in_round(start, id));
            let edge = choose |edge: int| prefix.boundaries[start as int] <= edge < prefix.boundaries[rounds as int]
                && #[trigger] prefix.trace.actions[edge].starts_stabilization(id);
            assert(start <= prefix.boundaries[start as int] <= edge);
            assert(self.starts_stabilization(id, edge as nat));
        };
    }

    /// If the caller completes arbitrarily many rounds of one execution,
    /// their compatible prefixes supply all premises of protocol convergence.
    proof fn converges_with_completed_rounds(self, prefixes: spec_fn(nat) -> CompletedRounds)
        requires forall |rounds: nat| #[trigger] self.agrees_with_rounds(prefixes(rounds), rounds),
        ensures self.is_fair(), self.eventually_ideal(),
    {
        self.rounds_supply_convergence_premises(prefixes);
        protocol_convergence(self, 0);
    }
}

} // verus!
