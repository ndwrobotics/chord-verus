#[cfg(verus_keep_ghost)]
use crate::ring::between;
use crate::ring::HostID;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {


pub const R: usize = 3; // Successor list length

pub enum Message {
    Empty,
    StabilizeFromSuccessorReq { request_id: nat },
    StabilizeFromSuccessorReply { request_id: nat, succ_list: Seq<HostID>, prdc: HostID },
    StabilizeFromPredecessorReq { request_id: nat },
    StabilizeFromPredecessorReply { request_id: nat, succ_list: Seq<HostID> },
    RectifyTrigger,
    RectifyRequest { request_id: nat, candidate: HostID },
    RectifyResponse { request_id: nat, candidate: HostID },
}

impl Message {
    /// Compares the variant and its payload, including successor order.
    pub open spec fn eq(&self, other: &Self) -> bool {
        *self == *other
    }
}

impl Default for Message {
    fn default() -> Self {
        Message::Empty
    }
}

pub struct Packet {
    pub(crate) src: HostID,
    pub(crate) dst: HostID,
    pub(crate) msg: Message,
}

impl Packet {
    pub(crate) closed spec fn stabilization_reply(self) -> Option<(HostID, Seq<HostID>)> {
        match self.msg {
            Message::StabilizeFromSuccessorReply { succ_list, .. }
            | Message::StabilizeFromPredecessorReply { succ_list, .. } => Some((self.src, succ_list)),
            _ => None,
        }
    }
}


pub struct HostState {
    pub(crate) id: HostID,
    pub(crate) is_live: bool,
    pub(crate) successors: Seq<HostID>,
    pub(crate) predecessor: HostID,
    /// The destination and message of an outstanding request.
    pub(crate) pending_request: Option<(HostID, Message)>,
    /// The next request ID for this host, including across failure and rejoin.
    pub(crate) next_request_id: nat,
}

impl HostState {
    pub(crate) open spec fn id(&self) -> HostID {
        self.id
    }

    pub(crate) open spec fn is_live(&self) -> bool {
        self.is_live
    }

    pub(crate) open spec fn successors(&self) -> Seq<HostID> {
        self.successors
    }

    pub(crate) open spec fn predecessor(&self) -> HostID {
        self.predecessor
    }

    /// Compares the full host state, including the order of successors.
    pub open spec fn eq(&self, other: &Self) -> bool {
        *self == *other
    }

    pub(crate) open spec fn valid_successors(&self, hosts: Map<HostID, HostState>) -> bool {
        let owner = self.id;
        self.successors.len() == R
            && self.successors.no_duplicates()
            && exists |id: HostID| {
                self.successors.contains(id) && match hosts.get(id) {
                    None => false,
                    Some(h) => h.is_live,
                }
            }
            && forall|i: int, j: int|
                0 <= i && j == i + 1 && j < self.successors.len()
                ==> {
                    // The owner's position occurs only at the start of the extended list.
                    owner != self.successors[j]
                        && #[trigger] between(
                            owner,
                            self.successors[i],
                            self.successors[j],
                        )
                }
            // TODO existence of a live host can probably be proven elsewhere as a lemma
    }

    pub(crate) closed spec fn has_initial_request_state(&self) -> bool {
        self.pending_request.is_none() && self.next_request_id == 0
    }

    pub(crate) closed spec fn pending_stabilization_is_closer(&self) -> bool {
        match self.pending_request {
            Some((peer, Message::StabilizeFromPredecessorReq { .. })) =>
                self.successors.len() > 0 && between(self.id, peer, self.successors[0]),
            _ => true,
        }
    }

    /// Checks positions supplied by the initial state or by host registration.
    pub(crate) closed spec fn has_valid_positions(&self) -> bool {
        self.id.well_formed()
            && self.predecessor.well_formed()
            && forall |i: int| 0 <= i < self.successors.len()
                ==> (#[trigger] self.successors[i]).well_formed()
    }

    pub(crate) closed spec fn init(&self) -> bool {
        !self.is_live && self.has_initial_request_state() && self.has_valid_positions()
    }

    pub(crate) open spec fn join(&self, hosts_before: Map<HostID, HostState>, contact: HostID) -> Option<Self> {
        if self.is_live {
            None
        } else {
            match hosts_before.get(contact) {
                Some(host)
                    if host.id == contact
                        && host.is_live
                        && host.successors.len() == R
                        && between(contact, self.id, host.successors[0])
                    => Some(Self {
                    is_live: true,
                    successors: host.successors,
                    predecessor: contact,
                    pending_request: None,
                    ..*self
                }),
                _ => None,
            }
        }
    }

    pub(crate) open spec fn fail(
        &self,
        hosts: Map<HostID, HostState>,
        prev: Self
    ) -> Option<Self> {
        let next = Self {
            is_live: false,
            pending_request: None,
            ..*self
        };
        if next.valid_successors(hosts) {
            Some(next)
        } else {
            None
        }
    }

    pub(crate) open spec fn send_request(&self, dst: HostID, msg: Message) -> (Self, Option<Packet>) {
        let next = Self {
            pending_request: Some((dst, msg)),
            next_request_id: self.next_request_id + 1,
            ..*self
        };
        (next, Some(Packet { src: self.id, dst, msg }))
    }

    pub(crate) open spec fn stabilize_from_successor_req(&self) -> Option<(Self, Option<Packet>)> {
        if self.is_live && self.pending_request.is_none() && self.successors.len() > 0 {
            Some(self.send_request(
                self.successors[0],
                Message::StabilizeFromSuccessorReq { request_id: self.next_request_id },
            ))
        } else {
            None
        }
    }

    pub(crate) open spec fn stabilize_from_successor_response(
        &self,
        src: HostID,
        dst: HostID,
        request_id: nat,
    ) -> Option<Packet> {
        if self.is_live && dst == self.id {
            Some(Packet {
                src: self.id,
                dst: src,
                msg: Message::StabilizeFromSuccessorReply {
                    request_id,
                    succ_list: self.successors,
                    prdc: self.predecessor,
                },
            })
        } else {
            None
        }
    }

    /// Refreshes the successor list, then queries a closer candidate or notifies the successor.
    pub(crate) open spec fn stabilize_from_successor_update(
        &self,
        src: HostID,
        dst: HostID,
        request_id: nat,
        succ_list: Seq<HostID>,
        prdc: HostID,
    ) -> Option<(Self, Option<Packet>)> {
        if self.is_live && dst == self.id
            && self.successors.len() > 0 && src == self.successors[0]
            && succ_list.len() == R
            && self.pending_request == Some((src, Message::StabilizeFromSuccessorReq { request_id }))
        {
            let next = Self {
                successors: seq![src] + succ_list.take((R - 1) as int),
                pending_request: None,
                ..*self
            };
            if between(self.id, prdc, src) {
                Some(next.send_request(
                    prdc,
                    Message::StabilizeFromPredecessorReq { request_id: next.next_request_id },
                ))
            } else {
                Some((next, Some(Packet {
                    src: self.id,
                    dst: src,
                    msg: Message::RectifyTrigger,
                })))
            }
        } else {
            None
        }
    }

    pub(crate) open spec fn stabilize_from_predecessor_response(
        &self,
        src: HostID,
        dst: HostID,
        request_id: nat,
    ) -> Option<Packet> {
        if self.is_live && dst == self.id {
            Some(Packet {
                src: self.id,
                dst: src,
                msg: Message::StabilizeFromPredecessorReply { request_id, succ_list: self.successors },
            })
        } else {
            None
        }
    }

    pub(crate) open spec fn stabilize_from_predecessor_update(
        &self,
        src: HostID,
        dst: HostID,
        request_id: nat,
        succ_list: Seq<HostID>,
    ) -> Option<(Self, Option<Packet>)> {
        if self.is_live && dst == self.id && succ_list.len() == R
            && self.pending_request == Some((src, Message::StabilizeFromPredecessorReq { request_id }))
        {
            let next = Self {
                successors: seq![src] + succ_list.take((R - 1) as int),
                pending_request: None,
                ..*self
            };
            Some((next, Some(Packet { src: self.id, dst: src, msg: Message::RectifyTrigger })))
        } else {
            None
        }
    }

    pub(crate) open spec fn rectification_request(
        &self,
        candidate: HostID,
        dst: HostID,
    ) -> Option<(Self, Option<Packet>)> {
        if self.is_live && dst == self.id && self.pending_request.is_none() {
            Some(self.send_request(
                self.predecessor,
                Message::RectifyRequest { request_id: self.next_request_id, candidate },
            ))
        } else {
            None
        }
    }

    pub(crate) open spec fn rectification_response(
        &self,
        src: HostID,
        dst: HostID,
        request_id: nat,
        candidate: HostID,
    ) -> Option<Packet> {
        if self.is_live && dst == self.id {
            Some(Packet { src: self.id, dst: src, msg: Message::RectifyResponse { request_id, candidate } })
        } else {
            None
        }
    }

    /// Consumes the reply from the current predecessor and adopts a strictly closer candidate.
    pub(crate) open spec fn rectification_update(
        &self,
        src: HostID,
        dst: HostID,
        request_id: nat,
        candidate: HostID,
    ) -> Option<Self> {
        if self.is_live && dst == self.id && src == self.predecessor
            && self.pending_request == Some((src, Message::RectifyRequest { request_id, candidate }))
        {
            let predecessor = if between(self.predecessor, candidate, self.id) {
                candidate
            } else {
                self.predecessor
            };
            Some(Self { predecessor, pending_request: None, ..*self })
        } else {
            None
        }
    }

    /// Times out the outstanding query when its peer is absent or dead.
    pub(crate) open spec fn handle_timeout(
        &self,
        hosts_before: Map<HostID, HostState>,
    ) -> Option<(Self, Option<Packet>)> {
        match self.pending_request {
            Some((peer, request)) if self.is_live
                && !(hosts_before.contains_key(peer) && hosts_before.index(peer).is_live) => {
                let idle = Self { pending_request: None, ..*self };
                match request {
                    Message::StabilizeFromSuccessorReq { .. }
                        if self.successors.len() > 0 && peer == self.successors[0] => {
                        let padding = self.successors.last().clockwise_next();
                        let next = Self { successors: self.successors.skip(1).push(padding), ..idle };
                        next.stabilize_from_successor_req()
                    },
                    Message::StabilizeFromPredecessorReq { .. } if self.successors.len() > 0 => {
                        Some((idle, Some(Packet {
                            src: self.id,
                            dst: self.successors[0],
                            msg: Message::RectifyTrigger,
                        })))
                    },
                    Message::RectifyRequest { candidate, .. } if peer == self.predecessor => {
                        Some((Self { predecessor: candidate, ..idle }, None))
                    },
                    _ => None,
                }
            },
            _ => None,
        }
    }

    /// Checks whether an enabled action takes `prev` to `self` with these packets.
    /// Joins read the pre-state map, and failures check the map after updating this host.
    /// A timeout reads the pre-state map and consumes no incoming packet.
    pub(crate) open spec fn step(
        &self,
        prev: &Self,
        hosts_before: Map<HostID, HostState>,
        received: Option<Packet>,
        sent: Option<Packet>,
    ) -> bool {
        (received.is_none() && prev.handle_timeout(hosts_before) == Some((*self, sent)))
        || match (received, sent) {
            (None, None) => {
                let hosts_after = hosts_before.insert(self.id, *self);
                prev.fail(hosts_after, *self) == Some(*self)
                    || (exists |contact: HostID|
                        #[trigger] prev.join(hosts_before, contact) == Some(*self))
            },
            (None, Some(packet)) => {
                prev.stabilize_from_successor_req() == Some((*self, Some(packet)))
            },
            (Some(Packet { src, dst, msg }), _) => match msg {
                Message::StabilizeFromSuccessorReq { request_id } => {
                    self.eq(prev) && sent.is_some()
                        && prev.stabilize_from_successor_response(src, dst, request_id) == sent
                },
                Message::StabilizeFromSuccessorReply { request_id, succ_list, prdc } => {
                    prev.stabilize_from_successor_update(src, dst, request_id, succ_list, prdc)
                        == Some((*self, sent))
                },
                Message::StabilizeFromPredecessorReq { request_id } => {
                    self.eq(prev) && sent.is_some()
                        && prev.stabilize_from_predecessor_response(src, dst, request_id) == sent
                },
                Message::StabilizeFromPredecessorReply { request_id, succ_list } => {
                    prev.stabilize_from_predecessor_update(src, dst, request_id, succ_list)
                        == Some((*self, sent))
                },
                Message::RectifyTrigger => {
                    prev.rectification_request(src, dst) == Some((*self, sent))
                },
                Message::RectifyRequest { request_id, candidate } => {
                    self.eq(prev) && sent.is_some()
                        && prev.rectification_response(src, dst, request_id, candidate) == sent
                },
                Message::RectifyResponse { request_id, candidate } => {
                    sent.is_none() && prev.rectification_update(src, dst, request_id, candidate)
                        == Some(*self)
                },
                _ => false,
            },
        }
    }

}

type HostExecution = spec_fn(nat) -> HostState;

}
