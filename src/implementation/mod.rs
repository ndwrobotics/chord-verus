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
use proofs::local_failure_matches_checks;
#[cfg(verus_keep_ghost)]
use refinement::{
    executes, executes_delivery, local_failure, model_hosts, model_triggers, packet_transition, refines_delivery,
    refines_step, timer_transition, trigger_membership,
};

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
    /// Constructs a live host for bootstrap. System-wide bootstrap checks belong to the driver.
    pub(crate) fn new(id: HostID, successors: [HostID; R], predecessor: HostID) -> (host: Self)
        ensures
            host.model().id() == id,
            host.model().successors() == successors@,
            host.model().predecessor() == predecessor,
            host.model().is_live(),
            host.model().has_initial_request_state(),
            host.model().has_valid_positions(),
    {
        #[cfg(verus_keep_ghost)]
        let [first, second, third] = successors;
        proof {
            use_type_invariant(id);
            use_type_invariant(predecessor);
            use_type_invariant(first);
            use_type_invariant(second);
            use_type_invariant(third);
            assert(successors@ =~= seq![first, second, third]);
        }
        broadcast use Set::lemma_map_contains;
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

    pub(crate) fn inactive(id: HostID) -> (host: Self)
        ensures host.model().id() == id, host.model().init(),
    {
        let mut host = Self::new(id, [id; R], id);
        let ghost live = host.model();
        host.is_live = false;
        assert(host.model() == (hosts::HostState { is_live: false, ..live }));
        host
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
        ensures
            self.model().join(model_hosts(hosts_before@), contact) == match result {
                Some(next) => Some(next.model()),
                None => None,
            },
            match result {
                Some(next) => next.model().id() == self.model().id() && next.model().is_live()
                    && next.model().step_with_action(
                        &self.model(), model_hosts(hosts_before@), hosts::HostAction::Join { contact }, None,
                    ),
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
        ensures
            local_failure(self.model(), model_hosts(hosts_before@)) == match result {
                Some(next) => Some(next.model()),
                None => None,
            },
            match result {
                Some(next) => next.model().id() == self.model().id() && !next.model().is_live()
                    && next.model().step_with_action(
                        &self.model(), model_hosts(hosts_before@), hosts::HostAction::Fail, None,
                    ),
                None => true,
            },
    {
        let [first, second, third] = self.successors;
        let owner = self.id;
        proof {
            assert(self.successors@ =~= seq![first, second, third]);
            local_failure_matches_checks(self.model(), model_hosts(hosts_before@), first, second, third);
        }
        if first.value == owner.value || second.value == owner.value || third.value == owner.value
            || first.value == third.value
            || !between_exec(owner, first, second)
            || !between_exec(owner, second, third)
        {
            return None;
        }

        // All entries differ from the failing host, so their liveness is unchanged by this failure.
        if is_live_host(hosts_before, first)
            || is_live_host(hosts_before, second)
            || is_live_host(hosts_before, third)
        {
            Some(Self { is_live: false, pending_request: None, ..self.copy_state() })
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
        hosts_before: &HashMap<u64, Self>,
        src: HostID,
        request_id: u64,
        succ_list: [HostID; R],
        prdc: HostID,
    ) -> (result: EventResult)
        requires self.is_live,
        ensures executes(result,
            self.model().stabilize_from_successor_update(
                model_hosts(hosts_before@), src, self.id, request_id as nat, succ_list@, prdc,
            ),
        ),
    {
        if src.value != self.successors[0].value {
            return Ok(None);
        }
        match self.pending_request {
            Some((peer, Message::StabilizeFromSuccessorReq { request_id: pending_id }))
                if peer.value == src.value && pending_id == request_id => {},
            _ => return Ok(None),
        }

        let successors = prepend_successor(src, succ_list);
        if !has_live_successor(hosts_before, successors) {
            return Ok(None);
        }

        let next = Self {
            successors,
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

    pub(crate) fn receive(&self, hosts_before: &HashMap<u64, Self>, packet: Packet)
        -> (result: Result<Delivery, CounterExhausted>)
        ensures
            executes_delivery(result, self.model(), model_hosts(hosts_before@), packet.model()),
            refines_delivery(result, *self, model_hosts(hosts_before@), packet.model()),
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
        match self.handle_packet(hosts_before, packet) {
            Ok(Some((next, sent))) => Ok(Delivery::Handled(next, sent)),
            Ok(None) => Ok(Delivery::Ignored),
            Err(error) => Err(error),
        }
    }

    fn handle_packet(&self, hosts_before: &HashMap<u64, Self>, packet: Packet) -> (result: EventResult)
        requires self.is_live, packet.dst == self.id,
        ensures
            executes(result, packet_transition(self.model(), model_hosts(hosts_before@), packet.model())),
            refines_step(
                result, *self, model_hosts(hosts_before@), hosts::HostAction::HandlePacket { packet: packet.model() },
            ),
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
                return self.stabilize_from_successor_update(hosts_before, src, request_id, succ_list, prdc);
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

                let successors = prepend_successor(src, succ_list);
                if !has_live_successor(hosts_before, successors) {
                    return Ok(None);
                }

                let next = Self {
                    successors,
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
            executes(result, timer_transition(self.model(), model_hosts(hosts_before@), timer_id)),
            refines_step(result, *self, model_hosts(hosts_before@), hosts::HostAction::Timeout),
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

fn has_live_successor(hosts_before: &HashMap<u64, HostState>, successors: [HostID; R]) -> (live: bool)
    ensures live == hosts::has_live_successor(model_hosts(hosts_before@), successors@),
{
    let [first, second, third] = successors;
    let live = is_live_host(hosts_before, first)
        || is_live_host(hosts_before, second)
        || is_live_host(hosts_before, third);
    proof {
        broadcast use vstd::seq::group_seq_axioms;
        assert(successors@ =~= seq![first, second, third]);
        assert(successors@.contains(first));
        assert(successors@.contains(second));
        assert(successors@.contains(third));
        if hosts::has_live_successor(model_hosts(hosts_before@), successors@) {
            let id = choose |id: HostID| #[trigger] successors@.contains(id)
                && model_hosts(hosts_before@).contains_key(id) && model_hosts(hosts_before@).index(id).is_live();
            let i = successors@.lemma_contains_to_index(id);
            assert(id == first || id == second || id == third);
        }
    }
    live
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
