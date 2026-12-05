//! Logical-tick scheduling and bounded packet service for the labeled protocol.

mod example;
mod membership;

use super::{protocol_convergence, SpecExecution, SystemAction};
use crate::{hosts::{HostAction, Packet}, ring::HostID};
use vstd::prelude::*;

verus! {

/// Edge t is the one action taken at tick t, and takes state t to state t + 1.
/// Stutters consume a tick just like any other edge.
ghost struct SynchronousBounds {
    max_delivery_delay: nat,
    stabilization_period: nat,
}

impl SystemAction {
    /// A label can act on at most one host. This test is independent of the state.
    spec fn acts_on(self, host: HostID) -> bool {
        match self {
            Self::Register { id } | Self::Host { id, .. } => id == host,
            Self::Stutter => false,
        }
    }
}

impl SpecExecution {
    /// All states in the inclusive interval contain this member.
    spec fn live_through(self, id: HostID, from: nat, through: nat) -> bool {
        forall |tick: nat| from <= tick <= through ==> #[trigger] self.trace(tick).is_member(id)
    }

    /// Every send is serviced by its deadline if both endpoints stay live from
    /// the post-send state through the state at the deadline edge.
    spec fn dispatches_within(self, max_delay: nat) -> bool {
        forall |sent_at: nat| {
            match #[trigger] (self.actions)(sent_at).sent_packet() {
                Some(packet) => {
                    let (src, dst) = packet.endpoints();
                    self.live_through(src, sent_at + 1, sent_at + max_delay)
                        && self.live_through(dst, sent_at + 1, sent_at + max_delay)
                        ==> exists |at: nat| sent_at < at <= sent_at + max_delay
                            && #[trigger] self.dispatches_send(at, sent_at)
                },
                None => true,
            }
        }
    }

    /// Each window of `period` edges with a live member in every pre-state
    /// includes a StartStabilize for that member.
    spec fn stabilizes_within(self, period: nat) -> bool {
        forall |id: HostID, start: nat|
            #[trigger] self.live_through(id, start, (start + period - 1) as nat)
                ==> exists |at: nat| start <= at < start + period
                    && #[trigger] self.starts_stabilization(id, at)
    }

    spec fn no_host_action(self, id: HostID, from: nat, until: nat) -> bool {
        forall |tick: nat| from <= tick < until ==> !#[trigger] (self.actions)(tick).acts_on(id)
    }

    /// Between sending and handling either kind of stabilization reply,
    /// the scheduler runs no label for its responder. Other hosts may act.
    /// The restriction applies to handled replies, including across membership
    /// changes. An obsolete reply discarded by its recipient needs no isolation.
    spec fn isolates_stabilization_reply_at(self, at: nat) -> bool {
        match (self.actions)(at) {
            SystemAction::Host {
                action: HostAction::HandlePacket { packet }, received_from: Some(origin), ..
            } => match packet.stabilization_reply() {
                Some((responder, _)) => self.no_host_action(responder, origin + 1, at),
                None => true,
            },
            _ => true,
        }
    }

    /// Both service bounds and responder isolation apply from tick zero,
    /// including before membership stabilizes.
    spec fn follows_synchronous_schedule(self, bounds: SynchronousBounds) -> bool {
        bounds.max_delivery_delay > 0 && bounds.stabilization_period > 0
            && self.dispatches_within(bounds.max_delivery_delay)
            && self.stabilizes_within(bounds.stabilization_period)
            && (forall |at: nat| #[trigger] self.isolates_stabilization_reply_at(at))
    }

    proof fn bounded_service_implies_fairness(self, bounds: SynchronousBounds)
        requires self.follows_synchronous_schedule(bounds),
        ensures self.is_fair(),
    {
        assert forall |sent_at: nat| {
            let sent = #[trigger] (self.actions)(sent_at).sent_packet();
            sent matches Some(packet) && self.remains_live_from(packet.endpoints().0, sent_at + 1)
                && self.remains_live_from(packet.endpoints().1, sent_at + 1)
        } implies (exists |at: nat| sent_at < at && #[trigger] self.dispatches_send(at, sent_at)) by {
            let (src, dst) = (self.actions)(sent_at).sent_packet().unwrap().endpoints();
            let deadline = sent_at + bounds.max_delivery_delay;
            assert(self.live_through(src, sent_at + 1, deadline));
            assert(self.live_through(dst, sent_at + 1, deadline));
        };
        assert(self.packets_eventually_dispatched());

        assert forall |id: HostID, start: nat| #[trigger] self.remains_live_from(id, start)
            implies (exists |at: nat| start <= at && #[trigger] self.starts_stabilization(id, at)) by {
            assert(self.live_through(id, start, (start + bounds.stabilization_period - 1) as nat));
        };
    }

    /// Initialization and registration supply the ID range even for inactive hosts.
    proof fn registered_id_is_well_formed(self, id: HostID, at: nat)
        requires self.is_valid(), self.trace(at).host_states.contains_key(id),
        ensures id.well_formed(),
        decreases at,
    {
        broadcast use vstd::map::group_map_lemmas;

        if at == 0 {
            self.trace(at).host_states.index(id).valid_id_and_successors();
        } else {
            let prev = (at - 1) as nat;
            assert(self.valid_step_at(prev));
            if self.trace(prev).host_states.contains_key(id) {
                self.registered_id_is_well_formed(id, prev);
            } else {
                assert((self.actions)(prev) == SystemAction::Register { id });
                self.trace(at).host_states.index(id).valid_id_and_successors();
            }
        }
    }

    /// With no label for this host, a valid step can update only other keys.
    proof fn untouched_host_is_unchanged(self, id: HostID, from: nat, until: nat)
        requires
            from <= until,
            forall |tick: nat| from <= tick < until ==> #[trigger] self.valid_step_at(tick),
            self.no_host_action(id, from, until),
        ensures self.trace(until).host_states.get(id) == self.trace(from).host_states.get(id),
        decreases until - from,
    {
        broadcast use vstd::map::group_map_lemmas;

        if from < until {
            let prev = (until - 1) as nat;
            assert(self.valid_step_at(prev));
            assert(!(self.actions)(prev).acts_on(id));
            assert(self.trace(until).host_states.get(id) == self.trace(prev).host_states.get(id));
            self.untouched_host_is_unchanged(id, from, prev);
        }
    }

    /// The valid send step establishes the snapshot. The scheduler preserves
    /// the sender's host entry from just after that step to the receive pre-state.
    proof fn handled_stabilization_reply_is_current(self, at: nat, packet: Packet, origin: nat)
        requires
            self.valid_step_at(at),
            (self.actions)(at) matches SystemAction::Host {
                action: HostAction::HandlePacket { packet: received }, received_from: Some(sent_at), ..
            } && received == packet && sent_at == origin,
            packet.stabilization_reply().is_some(),
            self.isolates_stabilization_reply_at(at),
            forall |tick: nat| origin <= tick < at ==> #[trigger] self.valid_step_at(tick),
        ensures self.trace(at).has_current_stabilization_reply(Some(packet)),
    {
        let (responder, snapshot) = packet.stabilization_reply().unwrap();
        assert(origin < at);
        assert(self.valid_step_at(origin));
        let before = self.trace(origin);
        let after = self.trace(origin + 1);
        let (id, action) = match (self.actions)(origin) {
            SystemAction::Host { id, action, .. } => (id, action),
            _ => { assert(false); return; },
        };
        let host = after.host_states.index(id);
        host.sent_stabilization_reply_preserves_sender(
            &before.host_states.index(id), before.host_states, action, packet, responder, snapshot,
        );
        assert(id == responder);
        assert(after.is_member(responder));
        self.untouched_host_is_unchanged(responder, origin + 1, at);
    }

    /// Only an explicit join can add a live member in a valid edge.
    proof fn valid_join_edge_preserves_invariant(self, at: nat)
        requires
            self.is_valid(), self.is_join(at),
            self.trace(at).invariant(), self.trace(at).live_hosts_well_formed(),
        ensures self.trace(at + 1).invariant(), self.trace(at + 1).live_hosts_well_formed(),
    {
        broadcast use vstd::map::group_map_lemmas;

        let before = self.trace(at);
        let after = self.trace(at + 1);
        let label = (self.actions)(at);
        let joined = choose |id: HostID| !before.is_member(id) && #[trigger] after.is_member(id);
        assert(self.valid_step_at(at));
        match label {
            SystemAction::Host { id, action, sent, .. } => {
                assert(id == joined);
                assert(after.host_states.index(id).step_with_action(
                    &before.host_states.index(id), before.host_states, action, sent,
                ));
                assert(action is Join);
                self.registered_id_is_well_formed(id, at);
                after.join_preserves_invariant(before, label);
            },
            SystemAction::Register { id } => {
                assert(id == joined);
                after.host_states.index(id).registration_is_inactive();
            },
            SystemAction::Stutter => assert(false),
        }
    }

    proof fn synchronous_preservation(self, bounds: SynchronousBounds)
        requires self.is_valid(), self.follows_synchronous_schedule(bounds),
        ensures self.invariant_preservation_assumptions(),
    {
        assert forall |at: nat| {
            let before = self.trace(at);
            let after = self.trace(at + 1);
            if #[trigger] self.is_join(at) {
                before.invariant() && before.live_hosts_well_formed()
                    ==> after.invariant() && after.live_hosts_well_formed()
            } else {
                after.next_non_join_with_current_replies(before)
            }
        } by {
            let before = self.trace(at);
            let after = self.trace(at + 1);
            let label = (self.actions)(at);
            assert(self.valid_step_at(at));
            if self.is_join(at) {
                if before.invariant() && before.live_hosts_well_formed() {
                    self.valid_join_edge_preserves_invariant(at);
                }
            } else {
                if let SystemAction::Host { id, action, sent, received_from } = label {
                    if let HostAction::HandlePacket { packet } = action {
                        if packet.stabilization_reply().is_some() {
                            assert(self.isolates_stabilization_reply_at(at));
                            self.handled_stabilization_reply_is_current(at, packet, received_from.unwrap());
                        }
                    } else if action.is_discard() {
                        after.packet_discard_stutters(before, id, action, sent);
                    }
                }
                after.label_witnesses_non_join_step(before, label);
            }
        };
    }
}

/// A valid, synchronously scheduled protocol trace eventually stays ideal
/// once membership stops changing.
proof fn synchronous_protocol_convergence(
    execution: SpecExecution, bounds: SynchronousBounds, stable_from: nat,
)
    requires
        execution.is_valid(),
        execution.follows_synchronous_schedule(bounds),
        execution.membership_stable_from(stable_from),
    ensures execution.eventually_ideal(),
{
    execution.bounded_service_implies_fairness(bounds);
    execution.synchronous_preservation(bounds);
    protocol_convergence(execution, stable_from);
}

}
