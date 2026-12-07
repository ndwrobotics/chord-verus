//! Verified host adapters used by the TCP node.

use super::BOOTSTRAP_NODES;
use crate::{
    hosts::{HostAction, R},
    implementation::{CounterExhausted, Delivery, EventResult, HostState, Packet},
    ring::HostID,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::{
    hosts,
    implementation::refinement::{
        discard_reason, model_packet, packet_transition, refines_delivery, refines_step,
    },
};

verus! {

pub(crate) open spec fn bootstrap_host(
    host: hosts::HostState, members: Seq<HostID>, index: nat,
) -> bool {
    let count = BOOTSTRAP_NODES as nat;
    host.id() == members[index as int]
        && host.is_live()
        && host.has_initial_request_state()
        && host.has_valid_positions()
        && host.successors() == seq![
            members[((index + 1) % count) as int],
            members[((index + 2) % count) as int],
            members[((index + 3) % count) as int],
        ]
}

/// The adapter's result ready to be queued by the TCP node.
pub(in crate::implementation) open spec fn outgoing(result: Result<Option<Packet>, CounterExhausted>) -> Option<Packet> {
    match result {
        Ok(sent) => sent,
        Err(_) => None,
    }
}

/// A committed local host action can be checked against any global host map.
pub(crate) open spec fn records_host_step(
    before: hosts::HostState, after: hosts::HostState, sent: Option<Packet>, action: Option<HostAction>,
) -> bool {
    match action {
        Some(action) => {
            &&& after.id() == before.id() && after.is_live() == before.is_live()
            &&& forall |states: Map<HostID, hosts::HostState>|
                #[trigger] after.step_with_action(&before, states, action, model_packet(sent))
        },
        None => after == before && sent.is_none(),
    }
}

/// Relates the committed host and optional outgoing packet to one local transition.
pub(in crate::implementation) open spec fn commits_transition(
    before: hosts::HostState,
    after: hosts::HostState,
    result: Result<Option<Packet>, CounterExhausted>,
    transition: Option<(hosts::HostState, Option<hosts::Packet>)>,
) -> bool {
    match transition {
        Some((next, _)) if next.next_request_id > u64::MAX || next.next_lookup_id > u64::MAX =>
            result is Err && after == before,
        Some((next, expected_send)) =>
            result matches Ok(sent) && model_packet(sent) == expected_send && after == next,
        None => result == Ok(None) && after == before,
    }
}

impl HostState {
    pub(in crate::implementation) fn new_network_host(members: [HostID; BOOTSTRAP_NODES], index: usize) -> (host: Self)
        requires index < BOOTSTRAP_NODES,
        ensures bootstrap_host(host.refine(), members@, index as nat),
    {
        let successors: [HostID; R] = [
            members[(index + 1) % BOOTSTRAP_NODES],
            members[(index + 2) % BOOTSTRAP_NODES],
            members[(index + 3) % BOOTSTRAP_NODES],
        ];
        assert(successors@ =~= seq![
            members@[((index as nat + 1) % (BOOTSTRAP_NODES as nat)) as int],
            members@[((index as nat + 2) % (BOOTSTRAP_NODES as nat)) as int],
            members@[((index as nat + 3) % (BOOTSTRAP_NODES as nat)) as int],
        ]);
        Self::new(members[index], successors, successors[2])
    }

    pub(in crate::implementation) fn apply_network_stabilization(&mut self)
        -> (observed: (Result<Option<Packet>, CounterExhausted>, Ghost<Option<HostAction>>))
        ensures
            commits_transition(
                old(self).refine(), final(self).refine(), observed.0,
                old(self).refine().stabilize_from_successor_req(),
            ),
            records_host_step(old(self).refine(), final(self).refine(), outgoing(observed.0), observed.1@),
            observed.1@ == None || observed.1@ == Some(HostAction::StartStabilize),
    {
        let ghost previous = *self;
        let step = self.stabilize_from_successor_req();
        let ghost applied = step;
        let ghost action = if applied matches Ok(Some(_)) {
            Some(HostAction::StartStabilize)
        } else {
            None
        };
        let result = self.commit_network_step(step);
        proof {
            if let Some(action) = action {
                assert forall |states: Map<HostID, hosts::HostState>|
                    #[trigger] self.refine().step_with_action(&previous.refine(), states, action, model_packet(outgoing(result)))
                by {
                    assert(refines_step(applied, previous, states, action));
                };
            }
        }
        (result, Ghost(action))
    }

    pub(in crate::implementation) fn apply_network_packet(&mut self, packet: Packet)
        -> (observed: (Result<Option<Packet>, CounterExhausted>, Ghost<Option<HostAction>>))
        ensures
            ({
                let before = old(self).refine();
                let packet = packet.model();
                let transition = if discard_reason(before, packet).is_some() {
                    None
                } else {
                    packet_transition(before, packet)
                };
                commits_transition(before, final(self).refine(), observed.0, transition)
            }),
            records_host_step(old(self).refine(), final(self).refine(), outgoing(observed.0), observed.1@),
            observed.1@ matches Some(action) ==> action.received_packet() == Some(packet.model()),
    {
        let ghost previous = *self;
        let delivery = self.receive(packet);
        let ghost observed_delivery = delivery;
        let ghost action = match observed_delivery {
            Ok(Delivery::Handled(..)) => Some(HostAction::HandlePacket { packet: packet.model() }),
            Ok(Delivery::Discarded(reason)) => Some(reason.model(packet.model())),
            _ => None,
        };
        let step = match delivery {
            Ok(Delivery::Handled(next, sent)) => Ok(Some((next, sent))),
            Ok(Delivery::Ignored) | Ok(Delivery::Discarded(_)) => Ok(None),
            Err(error) => Err(error),
        };
        let result = self.commit_network_step(step);
        proof {
            if let Some(action) = action {
                assert forall |states: Map<HostID, hosts::HostState>|
                    #[trigger] self.refine().step_with_action(&previous.refine(), states, action, model_packet(outgoing(result)))
                by {
                    assert(refines_delivery(observed_delivery, previous, states, packet.model()));
                };
            }
        }
        (result, Ghost(action))
    }

    fn commit_network_step(&mut self, step: EventResult)
        -> (result: Result<Option<Packet>, CounterExhausted>)
        ensures match step {
            Ok(Some((next, sent))) => final(self).refine() == next.refine() && result == Ok(sent),
            Ok(None) => final(self).refine() == old(self).refine() && result == Ok(None),
            Err(error) => final(self).refine() == old(self).refine() && result == Err(error),
        },
    {
        match step {
            Ok(Some((next, sent))) => {
                *self = next;
                Ok(sent)
            },
            Ok(None) => Ok(None),
            Err(error) => Err(error),
        }
    }
}

} // verus!
