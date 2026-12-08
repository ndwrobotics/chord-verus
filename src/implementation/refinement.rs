//! Abstraction from executable host state and packets to the protocol model.

use super::{
    CounterExhausted, Delivery, DiscardReason, EventResult, HostState, Message, Packet,
    TRIGGER_ID_SPACE,
};
use crate::{hosts, ring::HostID};
use vstd::prelude::*;

verus! {

impl Message {
    pub(crate) open spec fn model(self) -> hosts::Message {
        match self {
            Self::Empty => hosts::Message::Empty,
            Self::LookupRequest { request_id } => hosts::Message::LookupRequest { request_id: request_id as nat },
            Self::LookupReply { request_id, successor } =>
                hosts::Message::LookupReply { request_id: request_id as nat, successor },
            Self::StabilizeFromSuccessorReq { request_id } =>
                hosts::Message::StabilizeFromSuccessorReq { request_id: request_id as nat },
            Self::StabilizeFromSuccessorReply { request_id, succ_list, prdc } =>
                hosts::Message::StabilizeFromSuccessorReply {
                    request_id: request_id as nat, succ_list: succ_list@, prdc,
                },
            Self::StabilizeFromPredecessorReq { request_id } =>
                hosts::Message::StabilizeFromPredecessorReq { request_id: request_id as nat },
            Self::StabilizeFromPredecessorReply { request_id, succ_list } =>
                hosts::Message::StabilizeFromPredecessorReply {
                    request_id: request_id as nat, succ_list: succ_list@,
                },
            Self::RectifyTrigger { trigger_id } =>
                hosts::Message::RectifyTrigger { trigger_id: trigger_id as nat },
            Self::RectifyRequest { request_id, candidate } =>
                hosts::Message::RectifyRequest { request_id: request_id as nat, candidate },
            Self::RectifyResponse { request_id, candidate } =>
                hosts::Message::RectifyResponse { request_id: request_id as nat, candidate },
        }
    }
}

impl Packet {
    pub(crate) open spec fn model(self) -> hosts::Packet {
        hosts::Packet { src: self.src, dst: self.dst, msg: self.msg.model() }
    }
}

impl HostState {
    /// Map an executable host to its Chord protocol state.
    pub(crate) open spec fn refine(self) -> hosts::HostState {
        hosts::HostState {
            id: self.id,
            is_live: self.is_live,
            successors: self.successors@,
            predecessor: self.predecessor,
            pending_request: match self.pending_request {
                Some((peer, msg)) => Some((peer, msg.model())),
                None => None,
            },
            next_request_id: self.next_request_id as nat,
            lookup: self.lookup.model(),
            next_lookup_id: self.next_lookup_id as nat,
            handled_rectify_triggers: model_triggers(self.handled_rectify_triggers@.dom()),
        }
    }
}

pub(crate) open spec fn decode_trigger(key: u128) -> (HostID, nat) {
    (
        HostID { value: ((key as int) / (TRIGGER_ID_SPACE as int)) as u64 },
        ((key as int) % (TRIGGER_ID_SPACE as int)) as nat,
    )
}

pub(super) proof fn trigger_key_inverse(key: u128, sender: HostID, trigger_id: u64)
    requires key as int == sender.value as int * TRIGGER_ID_SPACE as int + trigger_id as int,
    ensures decode_trigger(key) == (sender, trigger_id as nat),
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        key as int, TRIGGER_ID_SPACE as int, sender.value as int, trigger_id as int,
    );
}

pub(crate) open spec fn model_triggers(keys: Set<u128>) -> Set<(HostID, nat)> {
    keys.map(|key: u128| decode_trigger(key))
}

pub(super) proof fn trigger_membership(keys: Set<u128>, key: u128, sender: HostID, trigger_id: u64)
    requires key as int == sender.value as int * TRIGGER_ID_SPACE as int + trigger_id as int,
    ensures keys.contains(key) == model_triggers(keys).contains((sender, trigger_id as nat)),
{
    broadcast use Set::lemma_map_contains;
    trigger_key_inverse(key, sender, trigger_id);
    if model_triggers(keys).contains((sender, trigger_id as nat)) {
        let other = choose |other: u128| keys.contains(other)
            && #[trigger] decode_trigger(other) == (sender, trigger_id as nat);
        let base = TRIGGER_ID_SPACE as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(other as int, base);
        assert(other as int / base <= u64::MAX);
        assert(other == key);
    }
}

impl HostState {
    pub(super) proof fn prove_recorded_trigger(
        &self, before: hosts::HostState, sender: HostID, trigger_id: u64, keys: Set<u128>, key: u128,
    )
        requires
            before == (hosts::HostState {
                handled_rectify_triggers: model_triggers(keys), ..self.refine()
            }),
            self.handled_rectify_triggers@.dom() == keys.insert(key),
            key as int == sender.value as int * TRIGGER_ID_SPACE as int + trigger_id as int,
        ensures self.refine() == (hosts::HostState {
            handled_rectify_triggers: before.handled_rectify_triggers.insert((sender, trigger_id as nat)),
            ..before
        }),
    {
        trigger_key_inverse(key, sender, trigger_id);
        keys.lemma_set_map_insert_commute(key, |key: u128| decode_trigger(key));
    }
}

pub(crate) open spec fn model_hosts(states: Map<u64, HostState>) -> Map<HostID, hosts::HostState> {
    Map::new(states.dom().map_by(|value: u64| HostID { value }, |id: HostID| id.value),
        |id: HostID| states.index(id.value).refine())
}

/// Errors and ignored events leave the input untouched and have no transition to refine.
pub(crate) open spec fn refines_step(
    result: EventResult,
    previous: HostState,
    states: Map<HostID, hosts::HostState>,
    action: hosts::HostAction,
) -> bool {
    match result {
        Ok(Some((next, sent))) => {
            &&& next.refine().id() == previous.refine().id()
            &&& next.refine().is_live() == previous.refine().is_live()
            &&& next.refine().step_with_action(&previous.refine(), states, action, model_packet(sent))
        },
        _ => true,
    }
}

impl DiscardReason {
    pub(crate) open spec fn model(self, packet: hosts::Packet) -> hosts::HostAction {
        match self {
            Self::StaleReply => hosts::HostAction::DiscardStaleReply { packet },
            Self::DuplicateRectifyTrigger => hosts::HostAction::DiscardDuplicateRectifyTrigger { packet },
        }
    }
}

pub(crate) open spec fn refines_delivery(
    result: Result<Delivery, CounterExhausted>,
    previous: HostState,
    states: Map<HostID, hosts::HostState>,
    packet: hosts::Packet,
) -> bool {
    match result {
        Ok(Delivery::Handled(next, sent)) => refines_step(
            Ok(Some((next, sent))), previous, states, hosts::HostAction::HandlePacket { packet },
        ),
        Ok(Delivery::Discarded(reason)) =>
            previous.refine().step_with_action(&previous.refine(), states, reason.model(packet), None),
        _ => true,
    }
}

pub(crate) open spec fn local_failure(
    previous: hosts::HostState, states: Map<HostID, hosts::HostState>,
) -> Option<hosts::HostState> {
    let next = hosts::HostState {
        is_live: false, pending_request: None, lookup: hosts::LookupStatus::Idle, ..previous
    };
    previous.fail(states.insert(previous.id(), next), next)
}

/// The timer selects a specific pending query before applying the protocol timeout.
pub(crate) open spec fn timer_transition(
    previous: hosts::HostState, states: Map<HostID, hosts::HostState>, timer_id: u64,
) -> Option<(hosts::HostState, Option<hosts::Packet>)> {
    let request_id = match previous.pending_request {
        Some((_, hosts::Message::StabilizeFromSuccessorReq { request_id }))
        | Some((_, hosts::Message::StabilizeFromPredecessorReq { request_id }))
        | Some((_, hosts::Message::RectifyRequest { request_id, .. })) => Some(request_id),
        _ => None,
    };
    if request_id == Some(timer_id as nat) {
        previous.handle_timeout(states)
    } else {
        None
    }
}

pub(crate) open spec fn reply_transition(
    previous: hosts::HostState, reply: Option<hosts::Packet>,
) -> Option<(hosts::HostState, Option<hosts::Packet>)> {
    match reply {
        Some(packet) => Some((previous, Some(packet))),
        None => None,
    }
}

pub(crate) open spec fn packet_transition(
    previous: hosts::HostState, packet: hosts::Packet,
) -> Option<(hosts::HostState, Option<hosts::Packet>)> {
    let hosts::Packet { src, dst, msg } = packet;
    match msg {
        hosts::Message::LookupRequest { request_id } =>
            reply_transition(previous, previous.lookup_response(src, dst, request_id)),
        hosts::Message::LookupReply { request_id, successor } =>
            previous.accept_lookup_reply(src, dst, request_id, successor),
        hosts::Message::StabilizeFromSuccessorReq { request_id } =>
            reply_transition(previous, previous.stabilize_from_successor_response(src, dst, request_id)),
        hosts::Message::StabilizeFromSuccessorReply { request_id, succ_list, prdc } =>
            previous.stabilize_from_successor_update(src, dst, request_id, succ_list, prdc),
        hosts::Message::StabilizeFromPredecessorReq { request_id } =>
            reply_transition(previous, previous.stabilize_from_predecessor_response(src, dst, request_id)),
        hosts::Message::StabilizeFromPredecessorReply { request_id, succ_list } =>
            previous.stabilize_from_predecessor_update(src, dst, request_id, succ_list),
        hosts::Message::RectifyTrigger { trigger_id } => previous.rectification_request(src, dst, trigger_id),
        hosts::Message::RectifyRequest { request_id, candidate } =>
            reply_transition(previous, previous.rectification_response(src, dst, request_id, candidate)),
        hosts::Message::RectifyResponse { request_id, candidate } =>
            match previous.rectification_update(src, dst, request_id, candidate) {
                Some(next) => Some((next, None)),
                None => None,
            },
        hosts::Message::Empty => None,
    }
}

pub(crate) open spec fn discard_reason(previous: hosts::HostState, packet: hosts::Packet)
    -> Option<DiscardReason>
{
    if previous.is_stale_reply(packet) {
        Some(DiscardReason::StaleReply)
    } else if previous.is_live() && packet.dst == previous.id()
        && (packet.rectify_trigger() matches Some(trigger) && previous.handled_rectify_trigger(trigger))
    {
        Some(DiscardReason::DuplicateRectifyTrigger)
    } else {
        None
    }
}

pub(crate) open spec fn executes(
    result: EventResult, expected: Option<(hosts::HostState, Option<hosts::Packet>)>,
) -> bool {
    match expected {
        Some((next, _)) if next.next_request_id > u64::MAX || next.next_lookup_id > u64::MAX => result is Err,
        _ => result is Ok && model_result(result) == expected,
    }
}

pub(crate) open spec fn executes_delivery(
    result: Result<Delivery, CounterExhausted>, previous: hosts::HostState, packet: hosts::Packet,
) -> bool {
    if let Some(reason) = discard_reason(previous, packet) {
        result matches Ok(Delivery::Discarded(actual)) && actual == reason
    } else {
        let expected = packet_transition(previous, packet);
        match result {
            Ok(Delivery::Handled(next, sent)) => executes(Ok(Some((next, sent))), expected),
            Ok(Delivery::Ignored) => expected.is_none(),
            Ok(Delivery::Discarded(_)) => false,
            Err(error) => executes(Err(error), expected),
        }
    }
}

pub(crate) open spec fn model_packet(packet: Option<Packet>) -> Option<hosts::Packet> {
    match packet {
        Some(packet) => Some(packet.model()),
        None => None,
    }
}

pub(crate) open spec fn model_result(result: EventResult) -> Option<(hosts::HostState, Option<hosts::Packet>)> {
    match result {
        Ok(Some((next, sent))) => Some((next.refine(), model_packet(sent))),
        _ => None,
    }
}

} // verus!
