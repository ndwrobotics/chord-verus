//! Deployable Chord node for a fixed bootstrap ring.

mod socket;
mod wire;

#[cfg(test)]
mod tests;

use self::socket::SocketNode;
#[cfg(verus_keep_ghost)]
use super::network_driver::{
    host_steps::{bootstrap_host, outgoing, records_host_step},
    local_trace::{model_receive, HostObservation, NodeTrace},
};
use super::{
    network_driver::{
        local_trace::{NodeStep, ReceivedPacket, SendOccurrence, SendWitness},
        BOOTSTRAP_NODES,
    },
    HostState, Message, Packet,
};
use crate::{hosts::HostAction, ring::HostID};
use std::{collections::VecDeque, io, net::SocketAddr};
use vstd::prelude::*;

verus! {

/// The ghost occurrence travels through the queues without changing any bytes.
#[derive(Clone, Copy)]
struct TaggedPacket {
    packet: Packet,
    occurrence: Ghost<SendOccurrence>,
}

/// The outgoing queue retains the witness issued by the emitting host step.
#[derive(Clone, Copy)]
struct QueuedSend {
    frame: TaggedPacket,
    witness: Ghost<SendWitness>,
}

type HandlerAttempt = (io::Result<bool>, Ghost<Option<NodeStep>>);

/// One node's host state, TCP listener, and maintenance queues.
pub struct NetworkNode {
    host: HostState,
    socket: SocketNode,
    outgoing: VecDeque<QueuedSend>,
    rectify_triggers: VecDeque<TaggedPacket>,
    maintenance_first: bool,
    stabilize_first: bool,
    members: Ghost<[HostID; BOOTSTRAP_NODES]>,
    member_index: Ghost<nat>,
    next_step: Ghost<nat>,
}

impl NetworkNode {
    pub(crate) closed spec fn host_state(&self) -> HostState {
        self.host
    }

    pub closed spec fn step_count(&self) -> nat {
        self.next_step@
    }

    pub(crate) closed spec fn bootstrap_members(&self) -> [HostID; BOOTSTRAP_NODES] {
        self.members@
    }

    pub(crate) closed spec fn bootstrap_index(&self) -> nat {
        self.member_index@
    }

    pub(crate) proof fn initial_host_facts(&self)
        requires self.has_verified_state(), self.step_count() == 0,
        ensures
            self.bootstrap_index() < BOOTSTRAP_NODES,
            self.bootstrap_members()@[0].value < self.bootstrap_members()@[1].value
                < self.bootstrap_members()@[2].value < self.bootstrap_members()@[3].value,
            bootstrap_host(self.host_state().refine(), self.bootstrap_members()@, self.bootstrap_index()),
    {
    }

    /// Each queued packet carries the witness for its earlier emission.
    closed spec fn well_formed(&self) -> bool {
        let members = (self.members@)@;
        &&& self.member_index@ < BOOTSTRAP_NODES
        &&& members[0].value < members[1].value < members[2].value < members[3].value
        &&& self.host.refine().id() == members[self.member_index@ as int]
        &&& forall |i: int| 0 <= i < self.outgoing@.len() ==> {
            let send = #[trigger] self.outgoing@[i];
            send.witness@.identifies(send.frame.packet, send.frame.occurrence@)
                && send.frame.occurrence@.host == self.host.refine().id().value
                && send.frame.occurrence@.event < self.step_count()
        }
    }

    pub closed spec fn has_verified_state(&self) -> bool {
        self.well_formed() && (self.step_count() == 0 ==>
            bootstrap_host(self.host.refine(), (self.members@)@, self.member_index@))
    }

    pub closed spec fn bootstrap_uses(
        &self, local_id: u64, members: [(u64, SocketAddr); BOOTSTRAP_NODES],
    ) -> bool {
        self.host.refine().id().value == local_id
            && (self.members@)@.map_values(|id: HostID| id.value).to_set()
                == members@.map_values(|member: (u64, SocketAddr)| member.0).to_set()
    }

    /// A receipt corresponds to exactly one call's committed host transition.
    pub closed spec fn records_step(&self, previous: &Self, record: Option<NodeStep>) -> bool {
        &&& self.has_verified_state()
        &&& self.members@ == previous.members@
        &&& self.member_index@ == previous.member_index@
        &&& match record {
            Some(step) =>
                step.valid()
                    && step.before == previous.host && step.after == self.host
                    && step.position.host == previous.host.refine().id().value
                    && step.position.event == previous.step_count()
                    && self.step_count() == previous.step_count() + 1,
            None => self.host == previous.host && self.step_count() == previous.step_count(),
        }
    }

    pub(crate) proof fn step_facts(&self, previous: &Self, record: Option<NodeStep>)
        requires self.records_step(previous, record),
        ensures
            self.has_verified_state(),
            self.bootstrap_members() == previous.bootstrap_members(),
            self.bootstrap_index() == previous.bootstrap_index(),
            match record {
                Some(step) =>
                    step.valid()
                        && step.before == previous.host_state() && step.after == self.host_state()
                        && step.position.host == previous.host_state().refine().id().value
                        && step.position.event == previous.step_count()
                        && self.step_count() == previous.step_count() + 1,
                None => self.host_state() == previous.host_state() && self.step_count() == previous.step_count(),
            },
    {
    }

    spec fn records_handler_attempt(&self, previous: &Self, result: HandlerAttempt) -> bool {
        self.records_step(previous, result.1@) && match result.0 {
            Ok(handled) => handled == result.1@.is_some(),
            Err(_) => true,
        }
    }

    pub(crate) closed spec fn matches_trace(&self, trace: NodeTrace) -> bool {
        self.has_verified_state() && trace.valid()
            && trace.members == self.members@ && trace.index == self.member_index@
            && trace.steps.len() == self.step_count() && trace.last() == self.host_state()
    }

    pub(crate) proof fn matched_trace_is_valid(&self, trace: NodeTrace)
        requires self.matches_trace(trace),
        ensures trace.valid(), trace.last() == self.host_state(),
    {
    }

    /// Start collecting a proof-side history from a bound node.
    pub(crate) proof fn bootstrap_trace(&self) -> (history: NodeTrace)
        requires self.has_verified_state(), self.step_count() == 0,
        ensures self.matches_trace(history),
    {
        NodeTrace {
            members: self.members@,
            index: self.member_index@,
            initial: self.host,
            steps: Seq::empty(),
        }
    }

    /// Record consecutive calls using the evidence returned by the executable loop.
    pub(crate) proof fn collect_step(&self, previous: &Self, history: NodeTrace, record: Option<NodeStep>)
        -> (next: NodeTrace)
        requires previous.matches_trace(history), self.records_step(previous, record),
        ensures next == history.with_step(record), self.matches_trace(next),
    {
        if let Some(step) = record {
            history.append_step(step);
        }
        history.with_step(record)
    }

    /// Binds this node's address and builds its part of the bootstrap ring.
    /// Every node must use the same address table and a different local ID.
    pub fn bind(
        local_id: u64,
        members: [(u64, SocketAddr); BOOTSTRAP_NODES],
    ) -> (result: io::Result<Self>)
        ensures result matches Ok(node) ==>
            node.has_verified_state() && node.step_count() == 0 && node.bootstrap_uses(local_id, members),
    {
        let (socket, ids, index) = match SocketNode::bind(local_id, members) {
            Ok(config) => config,
            Err(error) => return Err(error),
        };
        let host = HostState::new_network_host(ids, index);
        Ok(Self {
            host,
            socket,
            outgoing: VecDeque::new(),
            rectify_triggers: VecDeque::new(),
            maintenance_first: false,
            stabilize_first: true,
            members: Ghost(ids),
            member_index: Ghost(index as nat),
            next_step: Ghost(0nat),
        })
    }

    /// Takes one host step and attempts one queued TCP send. An I/O error can
    /// follow a committed transition, so the receipt is returned alongside the I/O result.
    pub fn step(&mut self) -> (result: (io::Result<()>, Ghost<Option<NodeStep>>))
        requires old(self).has_verified_state(),
        ensures
            final(self).has_verified_state(),
            final(self).step_count() <= old(self).step_count() + 1,
            final(self).records_step(old(self), result.1@),
            result.0.is_ok() ==>
                result.1@.is_some() && final(self).step_count() == old(self).step_count() + 1,
    {
        // Alternate which source gets first choice. Check the other source
        // only when the first did not call a host handler.
        let (event, Ghost(observed)) = if self.maintenance_first {
            let first = self.maintain();
            if matches!(first.0, Ok(false)) { self.poll_incoming() } else { first }
        } else {
            let first = self.poll_incoming();
            if matches!(first.0, Ok(false)) { self.maintain() } else { first }
        };
        self.maintenance_first = !self.maintenance_first;
        let (result, Ghost(record)) = match event {
            Err(error) => return (Err(error), Ghost(observed)),
            Ok(false) => {
                let ghost before = self.host;
                self.record(Ghost(before), Ok(None), Ghost(None), Ghost(None))
            },
            Ok(true) => (Ok(true), Ghost(observed)),
        };
        match result {
            Ok(_) => (self.flush_one(), Ghost(record)),
            Err(error) => (Err(error), Ghost(record)),
        }
    }

    /// Runs the node until an event-loop error occurs. A run starting at
    /// bootstrap preserves a complete local history in the proof.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn run(&mut self) -> io::Result<()>
        requires old(self).has_verified_state(),
        ensures final(self).has_verified_state(),
    {
        let ghost mut history = None::<NodeTrace>;
        proof {
            if self.step_count() == 0 {
                history = Some(self.bootstrap_trace());
            }
        }
        loop
            invariant
                self.has_verified_state(),
                history matches Some(log) ==> self.matches_trace(log),
        {
            let ghost previous = *self;
            let (result, Ghost(record)) = self.step();
            proof {
                if let Some(log) = history {
                    history = Some(self.collect_step(&previous, log, record));
                }
            }
            if let Err(error) = result {
                return Err(error);
            }
            socket::sleep();
        }
    }

    /// Returns true if this poll dispatched a packet to a host handler.
    fn poll_incoming(&mut self) -> (result: HandlerAttempt)
        requires old(self).has_verified_state(),
        ensures final(self).records_handler_attempt(old(self), result),
    {
        match self.socket.poll() {
            Ok(Some(packet)) => self.accept_packet(packet),
            Ok(None) => (Ok(false), Ghost(None)),
            Err(error) => (Err(error), Ghost(None)),
        }
    }

    fn accept_packet(&mut self, received: TaggedPacket) -> (result: HandlerAttempt)
        requires old(self).has_verified_state(),
        ensures final(self).records_handler_attempt(old(self), result),
    {
        let packet = received.packet;
        if packet.dst.value != self.host.id.value
            || packet.src.value == self.host.id.value
            || !self.socket.knows(packet.src)
        {
            return (Ok(false), Ghost(None));
        }
        if matches!(packet.msg, Message::RectifyTrigger { .. }) {
            self.rectify_triggers.push_back(received);
            (Ok(false), Ghost(None))
        } else {
            self.deliver(received)
        }
    }

    /// Returns true if a stabilization or deferred rectification handler ran.
    fn maintain(&mut self) -> (result: HandlerAttempt)
        requires old(self).has_verified_state(),
        ensures final(self).records_handler_attempt(old(self), result),
    {
        if self.host.pending_request.is_some() {
            return (Ok(false), Ghost(None));
        }
        // Give both choices a turn when a trigger and a stabilization are ready.
        let due = self.socket.stabilization_due();
        if due.is_some() && (self.stabilize_first || self.rectify_triggers.len() == 0) {
            let ghost before = self.host;
            let (result, Ghost(action)) = self.host.apply_network_stabilization();
            let had_send = matches!(result, Ok(Some(_)));
            let recorded = self.record(Ghost(before), result, Ghost(action), Ghost(None));
            if recorded.0.is_ok() && had_send {
                self.socket.defer_stabilization(due.unwrap());
                self.stabilize_first = false;
            }
            recorded
        } else if let Some(trigger) = self.rectify_triggers.pop_front() {
            let recorded = self.deliver(trigger);
            if recorded.0.is_ok() {
                self.stabilize_first = true;
            }
            recorded
        } else {
            (Ok(false), Ghost(None))
        }
    }

    fn deliver(&mut self, received: TaggedPacket) -> (result: HandlerAttempt)
        requires old(self).has_verified_state(),
        ensures final(self).records_handler_attempt(old(self), result), result.1@.is_some(),
    {
        let ghost before = self.host;
        let (sent, Ghost(action)) = self.host.apply_network_packet(received.packet);
        let ghost receipt = if action.is_some() {
            Some(ReceivedPacket { packet: received.packet, from: received.occurrence@ })
        } else {
            None
        };
        self.record(Ghost(before), sent, Ghost(action), Ghost(receipt))
    }

    fn record(
        &mut self,
        Ghost(before): Ghost<HostState>,
        result: Result<Option<Packet>, super::CounterExhausted>,
        Ghost(action): Ghost<Option<HostAction>>,
        Ghost(received): Ghost<Option<ReceivedPacket>>,
    ) -> (recorded: HandlerAttempt)
        requires
            old(self).well_formed(),
            before.refine().id() == old(self).host.refine().id(),
            records_host_step(before.refine(), old(self).host.refine(), outgoing(result), action),
            match action {
                Some(action) => action.received_packet() == model_receive(received),
                None => received.is_none(),
            },
        ensures
            final(self).has_verified_state(),
            final(self).host == old(self).host,
            final(self).members@ == old(self).members@,
            final(self).member_index@ == old(self).member_index@,
            final(self).step_count() == old(self).step_count() + 1,
            recorded.1@ matches Some(step) && step.valid() && step.before == before
                && step.after == final(self).host && step.position.event == old(self).step_count()
                && step.observation == (HostObservation { action, sent: outgoing(result), received }),
            recorded.0.is_ok() == result.is_ok(),
            recorded.0.is_ok() ==> recorded.0 == Ok(true),
    {
        let ghost position = SendOccurrence {
            host: self.host.refine().id().value, event: self.step_count(),
        };
        let ghost step = NodeStep {
            position,
            before,
            after: self.host,
            observation: HostObservation { action, sent: outgoing(result), received },
        };
        let ghost queued = self.outgoing@;
        self.next_step = Ghost(position.event + 1);

        let result = match result {
            Ok(Some(packet)) => {
                let ghost witness;
                proof { witness = step.send_witness(packet); }
                self.outgoing.push_back(QueuedSend {
                    frame: TaggedPacket { packet, occurrence: Ghost(position) },
                    witness: Ghost(witness),
                });
                Ok(true)
            },
            Ok(None) => Ok(true),
            Err(_) => Err(socket::counter_exhausted()),
        };
        proof {
            assert forall |i: int| 0 <= i < self.outgoing@.len() implies ({
                let send = #[trigger] self.outgoing@[i];
                send.witness@.identifies(send.frame.packet, send.frame.occurrence@)
                    && send.frame.occurrence@.host == self.host.refine().id().value
                    && send.frame.occurrence@.event < self.step_count()
            }) by {
                if i < queued.len() {
                    assert(self.outgoing@[i] == queued[i]);
                }
            };
        }
        (result, Ghost(Some(step)))
    }

    fn flush_one(&mut self) -> io::Result<()>
        requires old(self).has_verified_state(),
        ensures final(self).records_step(old(self), None),
    {
        let ghost queued = self.outgoing@;
        let Some(packet) = self.outgoing.pop_front() else { return Ok(()); };
        let result = match self.socket.try_send(packet) {
            Ok(false) => {
                self.outgoing.push_back(packet);
                Ok(())
            },
            Ok(true) => Ok(()),
            Err(error) => Err(error),
        };
        proof {
            assert forall |i: int| 0 <= i < self.outgoing@.len() implies ({
                let send = #[trigger] self.outgoing@[i];
                send.witness@.identifies(send.frame.packet, send.frame.occurrence@)
                    && send.frame.occurrence@.host == self.host.refine().id().value
                    && send.frame.occurrence@.event < self.step_count()
            }) by {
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
