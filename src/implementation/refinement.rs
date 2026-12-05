//! Abstraction from executable host state and packets to the protocol model.

use super::{CounterExhausted, Delivery, DiscardReason, EventResult, HostState, Message, Packet, TRIGGER_ID_SPACE};
use crate::{hosts, ring::HostID};
use vstd::prelude::*;

verus! {

impl Message {
    pub(crate) open spec fn model(self) -> hosts::Message {
        match self {
            Self::Empty => hosts::Message::Empty,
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
    pub(crate) open spec fn model(self) -> hosts::HostState {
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
                handled_rectify_triggers: model_triggers(keys), ..self.model()
            }),
            self.handled_rectify_triggers@.dom() == keys.insert(key),
            key as int == sender.value as int * TRIGGER_ID_SPACE as int + trigger_id as int,
        ensures self.model() == (hosts::HostState {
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
        |id: HostID| states.index(id.value).model())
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
            &&& next.model().id() == previous.model().id()
            &&& next.model().is_live() == previous.model().is_live()
            &&& next.model().step_with_action(&previous.model(), states, action, model_packet(sent))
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
            previous.model().step_with_action(&previous.model(), states, reason.model(packet), None),
        _ => true,
    }
}

pub(crate) open spec fn model_packet(packet: Option<Packet>) -> Option<hosts::Packet> {
    match packet {
        Some(packet) => Some(packet.model()),
        None => None,
    }
}

pub(crate) open spec fn executes(result: EventResult, expected: Option<(hosts::HostState, Option<hosts::Packet>)>) -> bool {
    match expected {
        Some((next, _)) if next.next_request_id > u64::MAX => result is Err,
        _ => result is Ok && model_result(result) == expected,
    }
}

pub(crate) open spec fn model_result(result: EventResult) -> Option<(hosts::HostState, Option<hosts::Packet>)> {
    match result {
        Ok(Some((next, sent))) => Some((next.model(), model_packet(sent))),
        _ => None,
    }
}

} // verus!
