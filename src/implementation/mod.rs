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
#[cfg(test)]
mod tests;
#[cfg(verus_keep_ghost)]
use crate::hosts;
#[cfg(verus_keep_ghost)]
use proofs::failure_refines_step;
#[cfg(verus_keep_ghost)]
use refinement::{model_hosts, model_result, refines_step};

verus! {

#[derive(Clone, Copy)]
pub enum Message {
    Empty,
    StabilizeFromSuccessorReq { request_id: u64 },
    StabilizeFromSuccessorReply { request_id: u64, succ_list: [HostID; R], prdc: HostID },
    StabilizeFromPredecessorReq { request_id: u64 },
    StabilizeFromPredecessorReply { request_id: u64, succ_list: [HostID; R] },
    RectifyTrigger,
    RectifyRequest { request_id: u64, candidate: HostID },
    RectifyResponse { request_id: u64, candidate: HostID },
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

#[derive(Clone, Copy)]
pub struct HostState {
    pub(crate) id: HostID,
    pub(crate) is_live: bool,
    pub(crate) successors: [HostID; R],
    pub(crate) predecessor: HostID,
    /// The destination and message of an outstanding query.
    pub(crate) pending_request: Option<(HostID, Message)>,
    /// The next request ID for this host, including across failure and rejoin.
    pub(crate) next_request_id: u64,
}

impl HostState {
    /// Constructs a live host for bootstrap. System-wide bootstrap checks belong to the driver.
    pub(crate) fn new(id: HostID, successors: [HostID; R], predecessor: HostID) -> Self {
        Self {
            id,
            is_live: true,
            successors,
            predecessor,
            pending_request: None,
            next_request_id: 0,
        }
    }

    /// Joins using the contact's state before this transition.
    pub(crate) fn join(&self, hosts_before: &HashMap<u64, Self>, contact: HostID) -> (result: Option<Self>)
        ensures match result {
            Some(next) => next.model().step(&self.model(), model_hosts(hosts_before@), None, None),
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
                    ..*self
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
            Some(next) => next.model().step(&self.model(), model_hosts(hosts_before@), None, None),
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
            let next = Self { is_live: false, pending_request: None, ..*self };
            proof {
                assert(self.successors@ =~= seq![first, second, third]);
                failure_refines_step(self.model(), next.model(), model_hosts(hosts_before@), first, second, third);
            }
            Some(next)
        } else {
            None
        }
    }

    fn send_request(&self, dst: HostID, msg: Message) -> (result: EventResult)
        ensures result is Ok ==> model_result(result) == Some(self.model().send_request(dst, msg.model())),
    {
        match self.next_request_id.checked_add(1) {
            Some(next_request_id) => {
                let next = Self {
                    pending_request: Some((dst, msg)),
                    next_request_id,
                    ..*self
                };
                Ok(Some((next, Some(Packet { src: self.id, dst, msg }))))
            },
            None => Err(CounterExhausted),
        }
    }

    pub(crate) fn stabilize_from_successor_req(&self) -> (result: EventResult)
        ensures
            result is Ok ==> model_result(result) == self.model().stabilize_from_successor_req(),
            forall |states: Map<HostID, hosts::HostState>| refines_step(result, *self, states, None),
    {
        if !self.is_live || self.pending_request.is_some() {
            return Ok(None);
        }

        let msg = Message::StabilizeFromSuccessorReq { request_id: self.next_request_id };
        self.send_request(self.successors[0], msg)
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
        ensures result is Ok ==> model_result(result)
            == self.model().stabilize_from_successor_update(src, self.id, request_id as nat, succ_list@, prdc),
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
            ..*self
        };
        if between_exec(self.id, prdc, src) {
            let msg = Message::StabilizeFromPredecessorReq { request_id: next.next_request_id };
            next.send_request(prdc, msg)
        } else {
            Ok(Some((next, Some(Packet { src: self.id, dst: src, msg: Message::RectifyTrigger }))))
        }
    }

    pub(crate) fn receive(&self, packet: Packet) -> (result: EventResult)
        ensures forall |states: Map<HostID, hosts::HostState>|
            refines_step(result, *self, states, Some(packet.model())),
    {
        if !self.is_live || packet.dst.value != self.id.value {
            return Ok(None);
        }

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
                    ..*self
                };
                return Ok(Some((next, Some(Packet { src: self.id, dst: src, msg: Message::RectifyTrigger }))));
            },
            Message::RectifyTrigger => {
                if self.pending_request.is_some() {
                    return Ok(None);
                }
                let query = Message::RectifyRequest { request_id: self.next_request_id, candidate: src };
                return self.send_request(self.predecessor, query);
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
                return Ok(Some((Self { predecessor, pending_request: None, ..*self }, None)));
            },
            Message::Empty => return Ok(None),
        };
        Ok(Some((*self, Some(Packet { src: self.id, dst: src, msg: reply }))))
    }

    /// Applies a timer for the current request if its peer is absent or inactive.
    pub(crate) fn handle_timeout(&self, hosts_before: &HashMap<u64, Self>, timer_id: u64) -> (result: EventResult)
        ensures refines_step(result, *self, model_hosts(hosts_before@), None),
    {
        let (peer, request) = match self.pending_request {
            Some(pending) if self.is_live => pending,
            _ => return Ok(None),
        };
        if is_live_host(hosts_before, peer) {
            return Ok(None);
        }

        let idle = Self { pending_request: None, ..*self };
        let head = self.successors[0];
        match request {
            Message::StabilizeFromSuccessorReq { request_id }
                if request_id == timer_id && peer.value == head.value => {
                let next = Self { successors: rotate_successors(self.successors), ..idle };
                next.stabilize_from_successor_req()
            },
            Message::StabilizeFromPredecessorReq { request_id } if request_id == timer_id => {
                Ok(Some((idle, Some(Packet { src: self.id, dst: head, msg: Message::RectifyTrigger }))))
            },
            Message::RectifyRequest { request_id, candidate }
                if request_id == timer_id && peer.value == self.predecessor.value => {
                Ok(Some((Self { predecessor: candidate, ..idle }, None)))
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
