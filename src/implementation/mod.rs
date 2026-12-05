//! Executable host transitions for the Chord model.

use std::collections::HashMap;

use crate::{
    hosts::R,
    ring::{between_exec, HostID},
};
use vstd::prelude::*;

mod driver;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
mod refinement;
mod runner;
#[cfg(test)]
mod tests;
#[cfg(verus_keep_ghost)]
use crate::hosts;
#[cfg(verus_keep_ghost)]
use proofs::failure_refines_step;
#[cfg(verus_keep_ghost)]
use refinement::{executes, model_hosts, model_result, model_triggers, refines_delivery, refines_step, trigger_membership};

verus! {

#[derive(Clone, Copy)]
pub enum Message {
    Empty,
    StabilizeFromSuccessorReq { request_id: u64 },
    StabilizeFromSuccessorReply { request_id: u64, succ_list: [HostID; R], prdc: HostID },
    StabilizeFromPredecessorReq { request_id: u64 },
    StabilizeFromPredecessorReply { request_id: u64, succ_list: [HostID; R] },
    RectifyTrigger { trigger_id: u64 },
    RectifyRequest { request_id: u64, candidate: HostID },
    RectifyResponse { request_id: u64, candidate: HostID },
}

impl Message {
    fn query_id(self) -> (id: Option<u64>)
        ensures self.model().query_id() == match id {
            Some(id) => Some(id as nat),
            None => None,
        },
    {
        match self {
            Self::StabilizeFromSuccessorReq { request_id }
            | Self::StabilizeFromPredecessorReq { request_id }
            | Self::RectifyRequest { request_id, .. } => Some(request_id),
            _ => None,
        }
    }
}

impl Default for Message {
    fn default() -> Self {
        Message::Empty
    }
}

#[derive(Clone, Copy)]
pub struct Packet {
    pub(crate) src: HostID,
    pub(crate) dst: HostID,
    pub(crate) msg: Message,
}

#[derive(Debug)]
pub struct CounterExhausted;

// None ignores the event. A transition can update the host without sending a packet.
type EventResult = Result<Option<(HostState, Option<Packet>)>, CounterExhausted>;

#[derive(Clone, Copy, Debug)]
pub(crate) enum DiscardReason {
    StaleReply,
    DuplicateRectifyTrigger,
}

pub(crate) enum Delivery {
    Ignored,
    Discarded(DiscardReason),
    Handled(HostState, Option<Packet>),
}

pub struct HostState {
    pub(crate) id: HostID,
    pub(crate) is_live: bool,
    pub(crate) successors: [HostID; R],
    pub(crate) predecessor: HostID,
    /// The destination and message of an outstanding query.
    pub(crate) pending_request: Option<(HostID, Message)>,
    /// The next ID for a request or notification, including across failure and rejoin.
    pub(crate) next_request_id: u64,
    /// The high and low halves of each key hold the sender and notification ID.
    pub(crate) handled_rectify_triggers: HashMap<u128, ()>,
}

pub(crate) const TRIGGER_ID_SPACE: u128 = 0x1_0000_0000_0000_0000;

fn trigger_key(sender: HostID, trigger_id: u64) -> (key: u128)
    ensures key as int == sender.value as int * TRIGGER_ID_SPACE as int + trigger_id as int,
{
    sender.value as u128 * TRIGGER_ID_SPACE + trigger_id as u128
}

impl HostState {
    /// An unused position starts inactive. Joining supplies its actual pointers.
    fn inactive(id: HostID) -> (host: Self)
        ensures host.model().init(), host.model().id() == id,
    {
        proof { use_type_invariant(&id); }
        broadcast use Set::lemma_map_by_contains;
        let host = Self {
            is_live: false,
            id,
            successors: [id; R],
            predecessor: id,
            pending_request: None,
            next_request_id: 0,
            handled_rectify_triggers: HashMap::new(),
        };
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert(host.successors@ =~= seq![id, id, id]);
            host.model().inactive_initial_state_is_registration();
        }
        host
    }

    /// Constructs a live host. The runner checks the system-wide bootstrap conditions.
    pub(crate) fn new(id: HostID, successors: [HostID; R], predecessor: HostID) -> (host: Self)
        ensures
            host.model().id() == id,
            host.model().successors() == successors@,
            host.model().predecessor() == predecessor,
            host.model().is_live(),
            host.model().has_initial_request_state(),
    {
        broadcast use Set::lemma_map_by_contains;
        Self {
            id,
            is_live: true,
            successors,
            predecessor,
            pending_request: None,
            next_request_id: 0,
            handled_rectify_triggers: HashMap::new(),
        }
    }

    fn copy_state(&self) -> (copy: Self)
        ensures copy.model() == self.model(),
    {
        Self {
            handled_rectify_triggers: self.handled_rectify_triggers.clone(),
            ..*self
        }
    }

    /// Joins using the contact's state before this transition.
    pub(crate) fn join(&self, hosts_before: &HashMap<u64, Self>, contact: HostID) -> (result: Option<Self>)
        ensures match result {
            Some(next) => next.model().step_with_action(&self.model(), model_hosts(hosts_before@), hosts::HostAction::Join { contact }, None),
            None => true,
        },
    {
        if self.is_live {
            return None;
        }

        match hosts_before.get(&contact.value) {
            Some(host)
                if host.id.value == contact.value
                    && host.is_live
                    && between_exec(contact, self.id, host.successors[0]) =>
            {
                let next = Self {
                    is_live: true,
                    successors: host.successors,
                    predecessor: contact,
                    pending_request: None,
                    ..self.copy_state()
                };
                assert(self.model().join(model_hosts(hosts_before@), contact) == Some(next.model()));
                Some(next)
            },
            _ => None,
        }
    }

    /// Computes the host-local failure transition. The driver must also check the system invariant.
    fn fail(&self, hosts_before: &HashMap<u64, Self>) -> (result: Option<Self>)
        ensures match result {
            Some(next) => next.model().step_with_action(&self.model(), model_hosts(hosts_before@), hosts::HostAction::Fail, None),
            None => true,
        },
    {
        let first = self.successors[0];
        let second = self.successors[1];
        let third = self.successors[2];
        let owner = self.id;
        if first.value == owner.value || second.value == owner.value || third.value == owner.value
            || first.value == third.value
            || !between_exec(owner, first, second)
            || !between_exec(owner, second, third)
        {
            return None;
        }

        // All entries differ from the failing host, so their liveness is the same
        // in the pre-state and in the map with this host marked inactive.
        if is_live_host(hosts_before, first)
            || is_live_host(hosts_before, second)
            || is_live_host(hosts_before, third)
        {
            let next = Self { is_live: false, pending_request: None, ..self.copy_state() };
            proof {
                assert(self.successors@ =~= seq![first, second, third]);
                failure_refines_step(self.model(), next.model(), model_hosts(hosts_before@), first, second, third);
            }
            Some(next)
        } else {
            None
        }
    }

    fn send_request(self, dst: HostID, msg: Message) -> (result: EventResult)
        ensures executes(result, Some(self.model().send_request(dst, msg.model()))),
    {
        match self.next_request_id.checked_add(1) {
            Some(next_request_id) => {
                let next = Self {
                    pending_request: Some((dst, msg)),
                    next_request_id,
                    ..self
                };
                let src = next.id;
                Ok(Some((next, Some(Packet { src, dst, msg }))))
            },
            None => Err(CounterExhausted),
        }
    }

    fn send_rectify_trigger(mut self, dst: HostID) -> (result: EventResult)
        ensures executes(result, Some(self.model().send_rectify_trigger(dst))),
    {
        let trigger_id = self.next_request_id;
        match trigger_id.checked_add(1) {
            Some(next_request_id) => {
                let src = self.id;
                self.next_request_id = next_request_id;
                Ok(Some((self, Some(Packet {
                    src,
                    dst,
                    msg: Message::RectifyTrigger { trigger_id },
                }))))
            },
            None => Err(CounterExhausted),
        }
    }

    pub(crate) fn stabilize_from_successor_req(&self) -> (result: EventResult)
        ensures
            executes(result, self.model().stabilize_from_successor_req()),
            forall |states: Map<HostID, hosts::HostState>| refines_step(result, *self, states, hosts::HostAction::StartStabilize),
    {
        if !self.is_live || self.pending_request.is_some() {
            return Ok(None);
        }

        let msg = Message::StabilizeFromSuccessorReq { request_id: self.next_request_id };
        self.copy_state().send_request(self.successors[0], msg)
    }

    /// Refreshes the list and either queries a closer candidate or notifies the successor.
    fn stabilize_from_successor_update(
        &self,
        src: HostID,
        request_id: u64,
        succ_list: [HostID; R],
        prdc: HostID,
    ) -> (result: EventResult)
        requires self.is_live,
        ensures executes(result, self.model().stabilize_from_successor_update(src, self.id, request_id as nat, succ_list@, prdc)),
    {
        if src.value != self.successors[0].value {
            return Ok(None);
        }
        match self.pending_request {
            Some((peer, Message::StabilizeFromSuccessorReq { request_id: pending_id }))
                if peer.value == src.value && pending_id == request_id => {},
            _ => return Ok(None),
        }

        let next = Self {
            successors: prepend_successor(src, succ_list),
            pending_request: None,
            ..self.copy_state()
        };
        if between_exec(self.id, prdc, src) {
            let msg = Message::StabilizeFromPredecessorReq { request_id: next.next_request_id };
            next.send_request(prdc, msg)
        } else {
            next.send_rectify_trigger(src)
        }
    }

    fn is_stale_reply(&self, packet: Packet) -> (stale: bool)
        requires self.is_live, packet.dst == self.id,
        ensures stale == self.model().is_stale_reply(packet.model()),
    {
        let src = packet.src.value;
        match packet.msg {
            Message::StabilizeFromSuccessorReply { request_id, .. } => !matches!(
                self.pending_request,
                Some((peer, Message::StabilizeFromSuccessorReq { request_id: pending_id }))
                    if peer.value == src && pending_id == request_id
            ),
            Message::StabilizeFromPredecessorReply { request_id, .. } => !matches!(
                self.pending_request,
                Some((peer, Message::StabilizeFromPredecessorReq { request_id: pending_id }))
                    if peer.value == src && pending_id == request_id
            ),
            Message::RectifyResponse { request_id, candidate } => !matches!(
                self.pending_request,
                Some((peer, Message::RectifyRequest { request_id: pending_id, candidate: pending_candidate }))
                    if peer.value == src && pending_id == request_id && pending_candidate.value == candidate.value
            ),
            _ => false,
        }
    }

    fn has_handled_trigger(&self, sender: HostID, trigger_id: u64) -> (handled: bool)
        ensures handled == self.model().handled_rectify_trigger((sender, trigger_id as nat)),
    {
        let key = trigger_key(sender, trigger_id);
        proof {
            trigger_membership(self.handled_rectify_triggers@.dom(), key, sender, trigger_id);
        }
        self.handled_rectify_triggers.contains_key(&key)
    }

    pub(crate) fn receive(&self, packet: Packet) -> (result: Result<Delivery, CounterExhausted>)
        ensures
            forall |states: Map<HostID, hosts::HostState>| refines_delivery(result, *self, states, packet.model()),
            if !self.is_live || packet.dst != self.id {
                matches!(result, Ok(Delivery::Ignored))
            } else if self.model().is_stale_reply(packet.model()) {
                matches!(result, Ok(Delivery::Discarded(DiscardReason::StaleReply)))
            } else if packet.model().rectify_trigger() matches Some(trigger)
                && self.model().handled_rectify_trigger(trigger) {
                matches!(result, Ok(Delivery::Discarded(DiscardReason::DuplicateRectifyTrigger)))
            } else {
                let transition = match result {
                    Ok(Delivery::Handled(next, sent)) => Ok(Some((next, sent))),
                    Ok(Delivery::Ignored) => Ok(None),
                    Ok(Delivery::Discarded(_)) => arbitrary(),
                    Err(error) => Err(error),
                };
                !matches!(result, Ok(Delivery::Discarded(_)))
                    && executes(transition, self.model().packet_transition(packet.model()))
            },
    {
        if !self.is_live || packet.dst.value != self.id.value {
            return Ok(Delivery::Ignored);
        }
        if self.is_stale_reply(packet) {
            return Ok(Delivery::Discarded(DiscardReason::StaleReply));
        }
        if let Message::RectifyTrigger { trigger_id } = packet.msg {
            if self.has_handled_trigger(packet.src, trigger_id) {
                return Ok(Delivery::Discarded(DiscardReason::DuplicateRectifyTrigger));
            }
        }
        match self.handle_packet(packet) {
            Ok(Some((next, sent))) => Ok(Delivery::Handled(next, sent)),
            Ok(None) => Ok(Delivery::Ignored),
            Err(error) => Err(error),
        }
    }

    fn handle_packet(&self, packet: Packet) -> (result: EventResult)
        requires self.is_live, packet.dst == self.id,
        ensures
            forall |states: Map<HostID, hosts::HostState>|
                refines_step(result, *self, states, hosts::HostAction::HandlePacket { packet: packet.model() }),
            executes(result, self.model().packet_transition(packet.model())),
    {
        let src = packet.src;
        let reply = match packet.msg {
            Message::StabilizeFromSuccessorReq { request_id } => {
                Message::StabilizeFromSuccessorReply {
                    request_id,
                    succ_list: self.successors,
                    prdc: self.predecessor,
                }
            },
            Message::StabilizeFromSuccessorReply { request_id, succ_list, prdc } => {
                return self.stabilize_from_successor_update(src, request_id, succ_list, prdc);
            },
            Message::StabilizeFromPredecessorReq { request_id } => {
                Message::StabilizeFromPredecessorReply { request_id, succ_list: self.successors }
            },
            Message::StabilizeFromPredecessorReply { request_id, succ_list } => {
                match self.pending_request {
                    Some((peer, Message::StabilizeFromPredecessorReq { request_id: pending_id }))
                        if peer.value == src.value && pending_id == request_id => {},
                    _ => return Ok(None),
                }

                let next = Self {
                    successors: prepend_successor(src, succ_list),
                    pending_request: None,
                    ..self.copy_state()
                };
                return next.send_rectify_trigger(src);
            },
            Message::RectifyTrigger { trigger_id } => {
                if self.pending_request.is_some() || self.has_handled_trigger(src, trigger_id) {
                    return Ok(None);
                }
                let key = trigger_key(src, trigger_id);
                let query = Message::RectifyRequest { request_id: self.next_request_id, candidate: src };
                let dst = self.predecessor;
                let mut next = self.copy_state();
                let ghost before = next.model();
                let ghost keys = next.handled_rectify_triggers@.dom();
                next.handled_rectify_triggers.insert(key, ());
                proof {
                    assert(before.handled_rectify_triggers == model_triggers(keys));
                    next.prove_recorded_trigger(before, src, trigger_id, keys, key);
                }
                return next.send_request(dst, query);
            },
            Message::RectifyRequest { request_id, candidate } => {
                Message::RectifyResponse { request_id, candidate }
            },
            Message::RectifyResponse { request_id, candidate } => {
                if src.value != self.predecessor.value {
                    return Ok(None);
                }
                match self.pending_request {
                    Some((peer, Message::RectifyRequest { request_id: pending_id, candidate: pending_candidate }))
                        if peer.value == src.value && pending_id == request_id
                            && pending_candidate.value == candidate.value => {},
                    _ => return Ok(None),
                }

                let predecessor = if between_exec(self.predecessor, candidate, self.id) {
                    candidate
                } else {
                    self.predecessor
                };
                return Ok(Some((Self { predecessor, pending_request: None, ..self.copy_state() }, None)));
            },
            Message::Empty => return Ok(None),
        };
        Ok(Some((self.copy_state(), Some(Packet { src: self.id, dst: src, msg: reply }))))
    }

    /// Applies a timer for the current request if its peer is absent or inactive.
    pub(crate) fn handle_timeout(&self, hosts_before: &HashMap<u64, Self>, timer_id: u64) -> (result: EventResult)
        ensures
            refines_step(result, *self, model_hosts(hosts_before@), hosts::HostAction::Timeout),
            executes(result,
                if self.model().pending_request matches Some((_, msg)) && msg.query_id() == Some(timer_id as nat) {
                    self.model().handle_timeout(model_hosts(hosts_before@))
                } else {
                    None
                }),

    {
        let (peer, request) = match self.pending_request {
            Some(pending) if self.is_live => pending,
            _ => return Ok(None),
        };
        if is_live_host(hosts_before, peer) {
            return Ok(None);
        }

        let head = self.successors[0];
        match request {
            Message::StabilizeFromSuccessorReq { request_id }
                if request_id == timer_id && peer.value == head.value => {
                let next = Self {
                    successors: rotate_successors(self.successors),
                    pending_request: None,
                    ..self.copy_state()
                };
                let dst = next.successors[0];
                let msg = Message::StabilizeFromSuccessorReq { request_id: next.next_request_id };
                next.send_request(dst, msg)
            },
            Message::StabilizeFromPredecessorReq { request_id } if request_id == timer_id => {
                Self { pending_request: None, ..self.copy_state() }.send_rectify_trigger(head)
            },
            Message::RectifyRequest { request_id, candidate }
                if request_id == timer_id && peer.value == self.predecessor.value => {
                let next = Self { predecessor: candidate, pending_request: None, ..self.copy_state() };
                Ok(Some((next, None)))
            },
            _ => Ok(None),
        }
    }
}

fn prepend_successor(src: HostID, successors: [HostID; R]) -> (out: [HostID; R])
    ensures out@ == seq![src] + successors@.take((R - 1) as int),
{
    let out = [src, successors[0], successors[1]];
    assert(out@ =~= seq![src] + successors@.take((R - 1) as int));
    out
}

fn rotate_successors(successors: [HostID; R]) -> (out: [HostID; R])
    ensures out@ == successors@.skip(1).push(successors@.last().clockwise_next()),
{
    let padding = successors[2].clockwise_next_exec();
    let out = [successors[1], successors[2], padding];
    assert(out@ =~= successors@.skip(1).push(successors@.last().clockwise_next()));
    out
}

fn is_live_host(hosts: &HashMap<u64, HostState>, id: HostID) -> (live: bool)
    ensures live == (model_hosts(hosts@).contains_key(id) && model_hosts(hosts@).index(id).is_live()),
{
    match hosts.get(&id.value) {
        Some(host) => host.is_live,
        None => false,
    }
}

} // verus!
