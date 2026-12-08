//! One fixed-size, big-endian Chord packet frame per TCP connection.

use super::{Message, Packet};
use crate::{
    hosts::R,
    ring::{HostID, M},
};

// One tag, then source, destination, request or trigger ID, successor list,
// and one extra position for the predecessor or rectification candidate.
pub(super) const FRAME_LEN: usize = 1 + 8 * (R + 4);
pub(super) type Frame = [u8; FRAME_LEN];

pub(super) fn encode(packet: Packet) -> Option<Frame> {
    let (tag, request, successors, extra) = match packet.msg {
        Message::Empty => (0, 0, [0; R], 0),
        Message::LookupRequest { .. } | Message::LookupReply { .. } => return None,
        Message::StabilizeFromSuccessorReq { request_id } => (1, request_id, [0; R], 0),
        Message::StabilizeFromSuccessorReply {
            request_id,
            succ_list,
            prdc,
        } => (2, request_id, succ_list.map(|id| id.value), prdc.value),
        Message::StabilizeFromPredecessorReq { request_id } => (3, request_id, [0; R], 0),
        Message::StabilizeFromPredecessorReply {
            request_id,
            succ_list,
        } => (4, request_id, succ_list.map(|id| id.value), 0),
        Message::RectifyTrigger { trigger_id } => (5, trigger_id, [0; R], 0),
        Message::RectifyRequest {
            request_id,
            candidate,
        } => (6, request_id, [0; R], candidate.value),
        Message::RectifyResponse {
            request_id,
            candidate,
        } => (7, request_id, [0; R], candidate.value),
    };
    let fields = [packet.src.value, packet.dst.value, request]
        .into_iter()
        .chain(successors)
        .chain([extra]);
    let mut frame = [0; FRAME_LEN];
    frame[0] = tag;
    for (field, bytes) in fields.zip(frame[1..].chunks_exact_mut(8)) {
        bytes.copy_from_slice(&field.to_be_bytes());
    }
    Some(frame)
}

pub(super) fn decode(frame: &Frame) -> Option<Packet> {
    let mut fields = [0; R + 4];
    for (field, bytes) in fields.iter_mut().zip(frame[1..].chunks_exact(8)) {
        let mut word = [0; 8];
        word.copy_from_slice(bytes);
        *field = u64::from_be_bytes(word);
    }
    let [src, dst, request_id, successors @ .., extra] = fields;
    let src = position(src)?;
    let dst = position(dst)?;
    let msg = match frame[0] {
        0 => Message::Empty,
        1 => Message::StabilizeFromSuccessorReq { request_id },
        2 => Message::StabilizeFromSuccessorReply {
            request_id,
            succ_list: successor_list(successors)?,
            prdc: position(extra)?,
        },
        3 => Message::StabilizeFromPredecessorReq { request_id },
        4 => Message::StabilizeFromPredecessorReply {
            request_id,
            succ_list: successor_list(successors)?,
        },
        5 => Message::RectifyTrigger {
            trigger_id: request_id,
        },
        6 => Message::RectifyRequest {
            request_id,
            candidate: position(extra)?,
        },
        7 => Message::RectifyResponse {
            request_id,
            candidate: position(extra)?,
        },
        _ => return None,
    };
    Some(Packet { src, dst, msg })
}

fn position(value: u64) -> Option<HostID> {
    (value < 1u64 << M).then(|| HostID::new(value))
}

fn successor_list(values: [u64; R]) -> Option<[HostID; R]> {
    if values.iter().any(|&value| value >= 1u64 << M) {
        return None;
    }
    Some(values.map(HostID::new))
}
