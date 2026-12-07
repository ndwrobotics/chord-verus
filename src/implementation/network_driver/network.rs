//! Ghost network state at the trusted TCP packet interface.

use super::local_trace::{model_receive, NodeStep, ReceivedPacket, SendOccurrence};
use crate::{
    hosts,
    implementation::{refinement::model_packet, Packet},
};
use vstd::prelude::*;

verus! {

pub(crate) ghost struct NetworkSend {
    pub edge: nat,
    pub packet: Packet,
}

pub(crate) ghost struct ImplementationNetwork {
    pub sends: Map<SendOccurrence, NetworkSend>,
}

impl ImplementationNetwork {
    pub(crate) open spec fn init() -> Self {
        Self { sends: Map::empty() }
    }

    pub(crate) open spec fn origin(self, received: ReceivedPacket) -> Option<nat> {
        if self.sends.contains_key(received.from)
            && self.sends.index(received.from).packet == received.packet
        {
            Some(self.sends.index(received.from).edge)
        } else {
            None
        }
    }

    pub(crate) open spec fn admits(self, receipt: Option<NodeStep>) -> bool {
        match receipt {
            None => true,
            Some(step) => {
                &&& (step.observation.sent.is_some() ==> !self.sends.contains_key(step.position))
                &&& (step.observation.received matches Some(packet) ==> self.origin(packet).is_some())
            },
        }
    }

    /// Check a receive against the pre-state. Sending adds a logical emission.
    /// The history retains entries after delivery and across transport retries.
    pub(crate) open spec fn after_call(self, edge: nat, receipt: Option<NodeStep>) -> Self {
        match receipt {
            Some(step) => match step.observation.sent {
                Some(packet) => Self { sends: self.sends.insert(step.position, NetworkSend { edge, packet }) },
                None => self,
            },
            None => self,
        }
    }

    pub(crate) open spec fn packets(self) -> Set<hosts::Packet> {
        self.sends.dom().map(|position: SendOccurrence| self.sends.index(position).packet.model())
    }

    pub(super) proof fn project_call(self, edge: nat, receipt: Option<NodeStep>)
        requires self.admits(receipt),
        ensures
            self.after_call(edge, receipt).packets() == (match receipt {
                Some(step) => match model_packet(step.observation.sent) {
                    Some(packet) => self.packets().insert(packet),
                    None => self.packets(),
                },
                None => self.packets(),
            }),
            (receipt matches Some(step) && model_receive(step.observation.received).is_some())
                ==> self.packets().contains(model_receive(receipt.unwrap().observation.received).unwrap()),
    {
        broadcast use Set::lemma_map_contains;
        broadcast use vstd::map::group_map_lemmas;
        if let Some(step) = receipt {
            if let Some(received) = step.observation.received {
                assert(self.sends.dom().contains(received.from));
                assert(self.sends.index(received.from).packet == received.packet);
            }
            if let Some(packet) = step.observation.sent {
                let next = self.after_call(edge, receipt);
                assert(next.sends.dom() =~= self.sends.dom().insert(step.position));
                let next_packet = |position: SendOccurrence| next.sends.index(position).packet.model();
                let previous_packet = |position: SendOccurrence| self.sends.index(position).packet.model();
                assert(next.packets() =~= self.packets().insert(packet.model())) by {
                    assert forall |p| #[trigger] next.packets().contains(p) implies
                        self.packets().insert(packet.model()).contains(p) by {
                        let position = choose |position: SendOccurrence| #![auto]
                            next.sends.dom().contains(position) && next_packet(position) == p;
                        if position != step.position {
                            assert(self.sends.dom().contains(position));
                            assert(self.sends.index(position).packet.model() == p);
                        }
                    };
                    assert forall |p| #[trigger] self.packets().insert(packet.model()).contains(p) implies
                        next.packets().contains(p) by {
                        next.sends.dom().lemma_map_contains(next_packet, p);
                        if p == packet.model() {
                            assert(next.sends.dom().contains(step.position));
                            assert(next_packet(step.position) == p);
                        } else {
                            let position = choose |position: SendOccurrence| #![auto]
                                self.sends.dom().contains(position) && previous_packet(position) == p;
                            assert(position != step.position);
                            assert(next.sends.dom().contains(position));
                            assert(next_packet(position) == p);
                        }
                    };
                };
            }
        }
    }
}

} // verus!
