//! Deployable Chord node for a fixed bootstrap ring.

mod socket;
mod wire;

#[cfg(test)]
mod tests;

use self::socket::SocketNode;
#[cfg(verus_keep_ghost)]
use super::network_driver::local_trace::HostObservation;
use super::{
    network_driver::{
        local_trace::{NodeTrace, SendOccurrence},
        BOOTSTRAP_NODES,
    },
    HostState, Message, Packet,
};
use crate::hosts::HostAction;
use std::{collections::VecDeque, io, net::SocketAddr};
use vstd::prelude::*;

verus! {

/// The ghost occurrence travels through the queues without changing any bytes.
#[derive(Clone, Copy)]
struct TaggedPacket {
    packet: Packet,
    occurrence: Ghost<SendOccurrence>,
}

/// One node's host state, TCP listener, and maintenance queues.
pub struct NetworkNode {
    host: HostState,
    socket: SocketNode,
    outgoing: VecDeque<TaggedPacket>,
    rectify_triggers: VecDeque<TaggedPacket>,
    stabilize_first: bool,
    trace: Ghost<NodeTrace>,
}

impl NetworkNode {
    pub(crate) closed spec fn trace(&self) -> NodeTrace {
        self.trace@
    }

    pub(crate) closed spec fn host_state(&self) -> HostState {
        self.host
    }

    closed spec fn queued_send_is_recorded(&self, packet: TaggedPacket) -> bool {
        self.trace().records_send(packet.packet, packet.occurrence@)
    }

    /// The log ends at the executable host, and queued sends have a log entry.
    pub closed spec fn has_verified_trace(&self) -> bool {
        self.trace().valid()
            && self.trace().last() == self.host
            && forall |i: int| 0 <= i < self.outgoing@.len() ==>
                self.queued_send_is_recorded(#[trigger] self.outgoing@[i])
    }

    pub closed spec fn extends_trace(&self, previous: &Self) -> bool {
        self.trace().extends(previous.trace())
    }

    pub(crate) proof fn verified_trace_is_valid(&self)
        requires self.has_verified_trace(),
        ensures self.trace().valid(), self.trace().last() == self.host_state(),
    {
    }

    /// Binds this node's address and builds its part of the bootstrap ring.
    /// Every node must use the same address table and a different local ID.
    pub fn bind(
        local_id: u64,
        members: [(u64, SocketAddr); BOOTSTRAP_NODES],
    ) -> (result: io::Result<Self>)
        ensures result matches Ok(node) ==> node.has_verified_trace(),
    {
        let (socket, ids, index) = match SocketNode::bind(local_id, members) {
            Ok(config) => config,
            Err(error) => return Err(error),
        };
        let host = HostState::new_network_host(ids, index);
        let ghost trace = NodeTrace {
            members: ids, index: index as nat, states: seq![host], events: Seq::empty(),
        };
        Ok(Self {
            host,
            socket,
            outgoing: VecDeque::new(),
            rectify_triggers: VecDeque::new(),
            stabilize_first: true,
            trace: Ghost(trace),
        })
    }

    /// Polls TCP, services maintenance, and attempts one queued send.
    pub fn step(&mut self) -> io::Result<()>
        requires old(self).has_verified_trace(),
        ensures
            final(self).has_verified_trace(),
            final(self).extends_trace(old(self)),
    {
        let ghost previous = self.trace();
        if let Err(error) = self.poll_incoming() {
            return Err(error);
        }
        let ghost after_poll = self.trace();
        let maintenance = self.maintain();
        proof { self.trace().extends_transitive(after_poll, previous); }
        if let Err(error) = maintenance {
            return Err(error);
        }
        self.flush_one()
    }

    /// Runs the node until an event-loop error occurs.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn run(&mut self) -> io::Result<()>
        requires old(self).has_verified_trace(),
        ensures final(self).has_verified_trace(),
    {
        loop
            invariant self.has_verified_trace(),
        {
            if let Err(error) = self.step() {
                return Err(error);
            }
            socket::sleep();
        }
    }

    fn poll_incoming(&mut self) -> io::Result<()>
        requires old(self).has_verified_trace(),
        ensures final(self).has_verified_trace(), final(self).trace().extends(old(self).trace()),
    {
        match self.socket.poll() {
            Ok(Some(packet)) => self.accept_packet(packet),
            Ok(None) => Ok(()),
            Err(error) => Err(error),
        }
    }

    fn accept_packet(&mut self, received: TaggedPacket) -> io::Result<()>
        requires old(self).has_verified_trace(),
        ensures final(self).has_verified_trace(), final(self).trace().extends(old(self).trace()),
    {
        let packet = received.packet;
        if packet.dst.value != self.host.id.value
            || packet.src.value == self.host.id.value
            || !self.socket.knows(packet.src)
        {
            return Ok(());
        }
        if matches!(packet.msg, Message::RectifyTrigger { .. }) {
            self.rectify_triggers.push_back(received);
            Ok(())
        } else {
            self.deliver(received)
        }
    }

    fn maintain(&mut self) -> io::Result<()>
        requires old(self).has_verified_trace(),
        ensures final(self).has_verified_trace(), final(self).trace().extends(old(self).trace()),
    {
        if self.host.pending_request.is_some() {
            return Ok(());
        }
        // Give both choices a turn when a trigger and a stabilization are ready.
        let due = self.socket.stabilization_due();
        if due.is_some() && (self.stabilize_first || self.rectify_triggers.len() == 0)
        {
            let (result, Ghost(action)) = self.host.apply_network_stabilization();
            let had_send = matches!(result, Ok(Some(_)));
            let result = self.record(result, Ghost(action), Ghost(None));
            if result.is_ok() && had_send {
                self.socket.defer_stabilization(due.unwrap());
                self.stabilize_first = false;
            }
            result
        } else if let Some(trigger) = self.rectify_triggers.pop_front() {
            let result = self.deliver(trigger);
            if result.is_ok() {
                self.stabilize_first = true;
            }
            result
        } else {
            Ok(())
        }
    }

    fn deliver(&mut self, received: TaggedPacket) -> io::Result<()>
        requires old(self).has_verified_trace(),
        ensures final(self).has_verified_trace(), final(self).trace().extends(old(self).trace()),
    {
        let (sent, Ghost(action)) = self.host.apply_network_packet(received.packet);
        let ghost origin = if action.is_some() { Some(received.occurrence@) } else { None };
        self.record(sent, Ghost(action), Ghost(origin))
    }

    fn record(
        &mut self,
        result: Result<Option<Packet>, super::CounterExhausted>,
        Ghost(action): Ghost<Option<HostAction>>,
        Ghost(origin): Ghost<Option<SendOccurrence>>,
    ) -> io::Result<()>
        requires
            old(self).trace().valid(),
            forall |i: int| 0 <= i < old(self).outgoing@.len() ==>
                old(self).queued_send_is_recorded(#[trigger] old(self).outgoing@[i]),
            super::network_driver::host_steps::records_host_step(
                old(self).trace().last().model(), old(self).host.model(),
                super::network_driver::host_steps::outgoing(result), action,
            ),
            match action {
                Some(action) => action.received_packet().is_some() == origin.is_some(),
                None => origin.is_none(),
            },
        ensures final(self).has_verified_trace(), final(self).trace().extends(old(self).trace()),
    {
        let ghost previous = self.trace();
        let ghost sent = super::network_driver::host_steps::outgoing(result);
        let ghost observation = HostObservation { action, sent, received_from: origin };
        let ghost queued = self.outgoing@;
        proof { previous.append_event(observation, self.host); }
        self.trace = Ghost(previous.append(observation, self.host));

        let result = match result {
            Ok(Some(packet)) => {
                let ghost occurrence = SendOccurrence {
                    host: previous.id().value, event: previous.events.len(),
                };
                self.outgoing.push_back(TaggedPacket { packet, occurrence: Ghost(occurrence) });
                Ok(())
            },
            Ok(None) => Ok(()),
            Err(_) => Err(socket::counter_exhausted()),
        };
        proof {
            assert forall |i: int| 0 <= i < self.outgoing@.len()
                implies self.queued_send_is_recorded(#[trigger] self.outgoing@[i]) by {
                if i < queued.len() {
                    assert(self.outgoing@[i] == queued[i]);
                }
            };
        }
        result
    }

    fn flush_one(&mut self) -> io::Result<()>
        requires old(self).has_verified_trace(),
        ensures final(self).has_verified_trace(), final(self).trace() == old(self).trace(),
    {
        let ghost queued = self.outgoing@;
        let Some(packet) = self.outgoing.pop_front() else { return Ok(()); };
        let result = match self.socket.try_send(packet, Ghost(self.trace())) {
            Ok(false) => {
                self.outgoing.push_back(packet);
                Ok(())
            },
            Ok(true) => Ok(()),
            Err(error) => Err(error),
        };
        proof {
            assert forall |i: int| 0 <= i < self.outgoing@.len()
                implies self.queued_send_is_recorded(#[trigger] self.outgoing@[i]) by {
                if i + 1 < queued.len() {
                    assert(self.outgoing@[i] == queued[i + 1]);
                } else {
                    assert(self.outgoing@[i] == queued[0]);
                }
            };
        }
        result
    }
}

} // verus!
