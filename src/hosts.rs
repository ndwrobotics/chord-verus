#[cfg(verus_keep_ghost)]
use crate::ring::between;
use crate::ring::HostID;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
pub(crate) mod routing;

verus! {


pub const R: usize = 3; // Successor list length

pub enum Message {
    Empty,
    LookupRequest { request_id: nat },
    LookupReply { request_id: nat, successor: HostID },
    StabilizeFromSuccessorReq { request_id: nat },
    StabilizeFromSuccessorReply { request_id: nat, succ_list: Seq<HostID>, prdc: HostID },
    StabilizeFromPredecessorReq { request_id: nat },
    StabilizeFromPredecessorReply { request_id: nat, succ_list: Seq<HostID> },
    RectifyTrigger { trigger_id: nat },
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
    pub(crate) closed spec fn endpoints(self) -> (HostID, HostID) {
        (self.src, self.dst)
    }

    pub(crate) closed spec fn stabilization_reply(self) -> Option<(HostID, Seq<HostID>)> {
        match self.msg {
            Message::StabilizeFromSuccessorReply { succ_list, .. }
            | Message::StabilizeFromPredecessorReply { succ_list, .. } => Some((self.src, succ_list)),
            _ => None,
        }
    }

    pub(crate) open spec fn rectify_trigger(self) -> Option<(HostID, nat)> {
        match self.msg {
            Message::RectifyTrigger { trigger_id } => Some((self.src, trigger_id)),
            _ => None,
        }
    }

    pub(crate) closed spec fn message(self) -> Message { self.msg }

    /// IDs in the maintenance request sequence.
    pub(crate) closed spec fn query_id(self) -> Option<nat> {
        match self.msg {
            Message::StabilizeFromSuccessorReq { request_id }
            | Message::StabilizeFromPredecessorReq { request_id }
            | Message::RectifyRequest { request_id, .. } => Some(request_id),
            _ => None,
        }
    }

    /// IDs in the maintenance request sequence.
    pub(crate) closed spec fn reply_id(self) -> Option<nat> {
        match self.msg {
            Message::StabilizeFromSuccessorReply { request_id, .. }
            | Message::StabilizeFromPredecessorReply { request_id, .. }
            | Message::RectifyResponse { request_id, .. } => Some(request_id),
            _ => None,
        }
    }
}

pub(crate) ghost enum HostAction {
    Join { contact: HostID },
    Fail,
    StartStabilize,
    StartLookup { start: HostID, key: HostID, limit: nat },
    LookupTimeout { request_id: nat },
    Timeout,
    HandlePacket { packet: Packet },
    DiscardStaleReply { packet: Packet },
    DiscardDuplicateRectifyTrigger { packet: Packet },
}

impl HostAction {
    pub(crate) open spec fn received_packet(self) -> Option<Packet> {
        match self {
            Self::HandlePacket { packet } | Self::DiscardStaleReply { packet }
                | Self::DiscardDuplicateRectifyTrigger { packet } => Some(packet),
            _ => None,
        }
    }

    pub(crate) open spec fn is_discard(self) -> bool {
        self is DiscardStaleReply || self is DiscardDuplicateRectifyTrigger
    }
}


pub struct HostState {
    pub(crate) id: HostID,
    pub(crate) is_live: bool,
    pub(crate) successors: Seq<HostID>,
    pub(crate) predecessor: HostID,
    /// The destination and message of an outstanding request.
    pub(crate) pending_request: Option<(HostID, Message)>,
    /// The next ID for a request or rectify trigger, including across failure and rejoin.
    pub(crate) next_request_id: nat,
    pub(crate) lookup: LookupStatus,
    pub(crate) next_lookup_id: nat,
    /// Sender and trigger ID for every notification that started rectification here.
    /// Keeping the full history across failure and rejoin allows out-of-order delivery.
    pub(crate) handled_rectify_triggers: Set<(HostID, nat)>,
}

pub(crate) enum LookupStatus {
    Idle,
    Waiting { peer: HostID, key: HostID, request_id: nat, remaining: nat },
    Found(HostID),
    Incomplete,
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

    pub(crate) closed spec fn request_counter(&self) -> nat {
        self.next_request_id
    }

    pub(crate) open spec fn pending_successor_request(&self) -> Option<(HostID, nat)> {
        match self.pending_request {
            Some((peer, Message::StabilizeFromSuccessorReq { request_id })) => Some((peer, request_id)),
            _ => None,
        }
    }

    pub(crate) closed spec fn pending_rectify_candidate(&self) -> Option<HostID> {
        match self.pending_rectify_request() {
            Some((_, _, candidate)) => Some(candidate),
            None => None,
        }
    }

    pub(crate) closed spec fn pending_rectify_request(&self) -> Option<(HostID, nat, HostID)> {
        match self.pending_request {
            Some((peer, Message::RectifyRequest { request_id, candidate })) => Some((peer, request_id, candidate)),
            _ => None,
        }
    }

    pub(crate) closed spec fn pending_predecessor_request(&self) -> Option<HostID> {
        match self.pending_request {
            Some((peer, Message::StabilizeFromPredecessorReq { .. })) => Some(peer),
            _ => None,
        }
    }

    pub(crate) open spec fn handled_rectify_trigger(&self, trigger: (HostID, nat)) -> bool {
        self.handled_rectify_triggers.contains(trigger)
    }

    /// The candidate installed by a valid host action, if it performs a rectify assignment.
    pub(crate) closed spec fn rectify_installation(&self, action: HostAction) -> Option<HostID> {
        match self.pending_rectify_candidate() {
            Some(candidate) => match action {
                HostAction::Timeout => Some(candidate),
                HostAction::HandlePacket { packet } if packet.msg is RectifyResponse
                    && between(self.predecessor, candidate, self.id) => Some(candidate),
                _ => None,
            },
            None => None,
        }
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

    pub(crate) open spec fn has_initial_request_state(&self) -> bool {
        self.pending_request.is_none() && self.next_request_id == 0
            && self.lookup is Idle && self.next_lookup_id == 0
            && self.handled_rectify_triggers.is_empty()
    }

    pub(crate) closed spec fn pending_stabilization_is_closer(&self) -> bool {
        match self.pending_request {
            Some((peer, Message::StabilizeFromPredecessorReq { .. })) =>
                self.successors.len() > 0 && between(self.id, peer, self.successors[0]),
            _ => true,
        }
    }

    /// Checks positions supplied by the initial state or by host registration.
    pub(crate) open spec fn has_valid_positions(&self) -> bool {
        self.id.well_formed()
            && self.predecessor.well_formed()
            && forall |i: int| 0 <= i < self.successors.len()
                ==> (#[trigger] self.successors[i]).well_formed()
    }

    pub(crate) open spec fn init(&self) -> bool {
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
                    lookup: LookupStatus::Idle,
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
            lookup: LookupStatus::Idle,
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

    /// Number the notification from the same sequence as requests, without opening a pending request.
    pub(crate) open spec fn send_rectify_trigger(&self, dst: HostID) -> (Self, Option<Packet>) {
        let msg = Message::RectifyTrigger { trigger_id: self.next_request_id };
        let next = Self { next_request_id: self.next_request_id + 1, ..*self };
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
                Some(next.send_rectify_trigger(src))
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
            Some(next.send_rectify_trigger(src))
        } else {
            None
        }
    }

    /// Record the trigger in the same step that starts the query to the current predecessor.
    pub(crate) open spec fn rectification_request(
        &self,
        candidate: HostID,
        dst: HostID,
        trigger_id: nat,
    ) -> Option<(Self, Option<Packet>)> {
        let trigger = (candidate, trigger_id);
        if self.is_live && dst == self.id && self.pending_request.is_none()
            && !self.handled_rectify_trigger(trigger)
        {
            let next = Self {
                handled_rectify_triggers: self.handled_rectify_triggers.insert(trigger),
                ..*self
            };
            Some(next.send_request(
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
                        Some(idle.send_rectify_trigger(self.successors[0]))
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

    /// Checks whether a protocol step with these packets can explain the host transition.
    /// Discarding a packet projects to stuttering at the system level.
    pub(crate) closed spec fn step(
        &self,
        prev: &Self,
        hosts_before: Map<HostID, HostState>,
        received: Option<Packet>,
        sent: Option<Packet>,
    ) -> bool {
        exists |action: HostAction| {
            !action.is_discard()
                && action.received_packet() == received
                && #[trigger] self.step_with_action(prev, hosts_before, action, sent)
        }
    }

    /// Checks the selected action against the host transition.
    pub(crate) open spec fn step_with_action(
        &self,
        prev: &Self,
        hosts_before: Map<HostID, HostState>,
        action: HostAction,
        sent: Option<Packet>,
    ) -> bool {
        match action {
            HostAction::Join { contact } => sent.is_none() && prev.join(hosts_before, contact) == Some(*self),
            HostAction::Fail => {
                let hosts_after = hosts_before.insert(self.id, *self);
                sent.is_none() && prev.fail(hosts_after, *self) == Some(*self)
            },
            HostAction::StartStabilize => sent.is_some()
                && prev.stabilize_from_successor_req() == Some((*self, sent)),
            HostAction::StartLookup { start, key, limit } =>
                prev.begin_lookup(start, key, limit) == Some((*self, sent)),
            HostAction::LookupTimeout { request_id } =>
                prev.lookup_timeout(request_id) == Some((*self, sent)),
            HostAction::Timeout => prev.handle_timeout(hosts_before) == Some((*self, sent)),
            HostAction::HandlePacket { packet: Packet { src, dst, msg } } => match msg {
                Message::LookupRequest { request_id } => self.eq(prev) && sent.is_some()
                    && prev.lookup_response(src, dst, request_id) == sent,
                Message::LookupReply { request_id, successor } =>
                    prev.accept_lookup_reply(src, dst, request_id, successor) == Some((*self, sent)),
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
                Message::RectifyTrigger { trigger_id } => {
                    prev.rectification_request(src, dst, trigger_id) == Some((*self, sent))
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
            HostAction::DiscardStaleReply { packet } => {
                self.eq(prev) && sent.is_none() && prev.is_stale_reply(packet)
            },
            HostAction::DiscardDuplicateRectifyTrigger { packet } => {
                self.eq(prev) && sent.is_none() && prev.is_live && packet.dst == prev.id
                    && (packet.rectify_trigger() matches Some(trigger)
                        && prev.handled_rectify_trigger(trigger))
            },
        }
    }

    pub(crate) open spec fn is_stale_reply(&self, packet: Packet) -> bool {
        self.is_live && packet.dst == self.id && match packet.msg {
            Message::LookupReply { request_id, .. } => !self.matches_lookup(packet.src, request_id),
            Message::StabilizeFromSuccessorReply { request_id, .. } =>
                self.pending_request != Some((packet.src, Message::StabilizeFromSuccessorReq { request_id })),
            Message::StabilizeFromPredecessorReply { request_id, .. } =>
                self.pending_request != Some((packet.src, Message::StabilizeFromPredecessorReq { request_id })),
            Message::RectifyResponse { request_id, candidate } =>
                self.pending_request != Some((packet.src, Message::RectifyRequest { request_id, candidate })),
            _ => false,
        }
    }

    pub(crate) proof fn action_projects_to_step(
        &self, prev: &Self, hosts_before: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
    )
        requires self.step_with_action(prev, hosts_before, action, sent),
        ensures
            if action.is_discard() {
                self.eq(prev) && sent.is_none()
            } else {
                self.step(prev, hosts_before, action.received_packet(), sent)
            },
    {
    }

}

type HostExecution = spec_fn(nat) -> HostState;

}
