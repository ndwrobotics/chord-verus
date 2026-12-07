//! Ghost step records and driver-owned histories.

use super::BOOTSTRAP_NODES;
use crate::{
    hosts::HostAction,
    implementation::{HostState, Packet},
    ring::HostID,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::host_steps::{bootstrap_host, records_host_step};

verus! {

/// A logical send is identified by the sender and its local host event index.
pub(crate) ghost struct SendOccurrence {
    pub host: u64,
    pub event: nat,
}

pub(crate) ghost struct ReceivedPacket {
    pub packet: Packet,
    pub from: SendOccurrence,
}

pub(crate) open spec fn model_receive(received: Option<ReceivedPacket>) -> Option<crate::hosts::Packet> {
    match received {
        Some(received) => Some(received.packet.model()),
        None => None,
    }
}

pub(crate) ghost struct HostObservation {
    pub action: Option<HostAction>,
    pub sent: Option<Packet>,
    pub received: Option<ReceivedPacket>,
}

/// The evidence returned by one executable node step.
pub ghost struct NodeStep {
    pub(crate) position: SendOccurrence,
    pub(crate) before: HostState,
    pub(crate) after: HostState,
    pub(crate) observation: HostObservation,
}

impl NodeStep {
    pub(crate) open spec fn valid(self) -> bool {
        let event = self.observation;
        &&& self.position.host == self.before.refine().id().value
        &&& records_host_step(self.before.refine(), self.after.refine(), event.sent, event.action)
        &&& match event.action {
            Some(action) => action.received_packet() == model_receive(event.received),
            None => event.received.is_none(),
        }
    }

    pub(crate) proof fn send_witness(self, packet: Packet) -> (witness: SendWitness)
        requires self.valid(), self.observation.sent == Some(packet),
        ensures witness.identifies(packet, self.position),
    {
        SendWitness { packet, position: self.position }
    }
}

/// Issued from an emitting step and retained for each attempt to send it.
pub(crate) ghost struct SendWitness {
    packet: Packet,
    position: SendOccurrence,
}

impl SendWitness {
    pub(crate) closed spec fn identifies(self, packet: Packet, position: SendOccurrence) -> bool {
        self.packet == packet && self.position == position
    }
}

/// A proof-side history, accumulated from actual step records.
pub(crate) ghost struct NodeTrace {
    pub members: [HostID; BOOTSTRAP_NODES],
    pub index: nat,
    pub initial: HostState,
    pub steps: Seq<NodeStep>,
}

impl NodeTrace {
    pub(crate) open spec fn id(self) -> HostID {
        self.members@[self.index as int]
    }

    pub(crate) open spec fn state_at(self, i: int) -> HostState {
        if i == 0 { self.initial } else { self.steps[i - 1].after }
    }

    pub(crate) open spec fn last(self) -> HostState {
        self.state_at(self.steps.len() as int)
    }

    pub(crate) open spec fn valid_step(self, i: int) -> bool {
        let step = self.steps[i];
        step.valid() && step.position.host == self.id().value
            && step.position.event == i && step.before == self.state_at(i)
    }

    pub(crate) open spec fn valid(self) -> bool {
        &&& self.index < BOOTSTRAP_NODES
        &&& self.members@[0].value < self.members@[1].value
            < self.members@[2].value < self.members@[3].value
        &&& bootstrap_host(self.initial.refine(), self.members@, self.index)
        &&& forall |i: int| 0 <= i < self.steps.len() ==> #[trigger] self.valid_step(i)
    }

    pub(crate) open spec fn with_step(self, step: Option<NodeStep>) -> Self {
        match step {
            Some(step) => Self { steps: self.steps.push(step), ..self },
            None => self,
        }
    }

    pub(crate) proof fn append_step(self, step: NodeStep)
        requires
            self.valid(),
            step.valid(),
            step.position.host == self.id().value,
            step.position.event == self.steps.len(),
            step.before == self.last(),
        ensures self.with_step(Some(step)).valid(),
    {
        let extended = self.with_step(Some(step));
        assert forall |i: int| 0 <= i < extended.steps.len()
            implies #[trigger] extended.valid_step(i) by {
            if i < self.steps.len() {
                assert(self.valid_step(i));
            }
        };
    }
}

} // verus!
