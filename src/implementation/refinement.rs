//! Abstraction from executable host state and packets to the protocol model.

use super::{EventResult, HostState, Message, Packet};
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
            Self::RectifyTrigger => hosts::Message::RectifyTrigger,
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
        }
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
    received: Option<hosts::Packet>,
) -> bool {
    match result {
        Ok(Some((next, sent))) => {
            &&& next.model().id() == previous.model().id()
            &&& next.model().is_live() == previous.model().is_live()
            &&& next.model().step(&previous.model(), states, received, model_packet(sent))
        },
        _ => true,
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
        Ok(Some((next, sent))) => Some((next.model(), model_packet(sent))),
        _ => None,
    }
}

} // verus!
