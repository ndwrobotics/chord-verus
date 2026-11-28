use vstd::prelude::*;

verus! {


// TODO move params
pub const K: usize = 3;
pub const M: u64 = 63;


pub struct RingPosition {
    pub(crate) value: u64
}

impl RingPosition {
    #[verifier::type_invariant]
    pub(crate) closed spec fn well_formed(self) -> bool {
        self.value < (1u64 << M)
    }

    pub fn new(value: u64) -> (out: Self)
    {
        assert((1u64 << M) > 0) by (bit_vector);
        Self { value: value % (1u64 << M) }
    }
}

pub struct HostID {
    id: u64
}

impl HostID {
    pub open spec fn position(&self) -> RingPosition{
        hash(&self)
    }
}

pub closed spec fn hash(value: &HostID) -> RingPosition {
    // Use the low M bits as the host's identifier on the ring.
    RingPosition { value: (value.id % (1u64 << M)) as u64 }
}

/// Returns true if p1 < p2 < p3 when interpreted as ring positions
/// (i.e. integers mod 1 << M)
pub open(crate) spec fn between(p1: RingPosition, p2: RingPosition, p3: RingPosition) -> (out: bool)
{
    p1.value < p2.value < p3.value
        || p2.value < p3.value < p1.value
        || p3.value < p1.value < p2.value
}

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
    src: HostID,
    dst: HostID,
    msg: Message,
}


pub struct Host {
    id: HostID,
    is_live: bool,
    successors: Seq<HostID>,
    predecessor: HostID,
    /// The destination and message of an outstanding request.
    pending_request: Option<(HostID, Message)>,
    /// The next request ID for this host, including across failure and rejoin.
    next_request_id: nat,
}

impl Host {

    /// Compares the full host state, including the order of successors.
    pub open spec fn eq(&self, other: &Self) -> bool {
        *self == *other
    }

    spec fn valid_successors(&self, hosts: Map<HostID, Host>) -> bool {
        self.successors.len() == K
            && self.successors.no_duplicates()
            && exists |id: HostID| {
                self.successors.contains(id) && match hosts.get(id) {
                    None => false,
                    Some(h) => h.is_live,
                }
            }
            && forall|i: int, j: int|
                0 <= i && j == i + 1 && j < self.successors.len()
                ==> between(
                    self.id.position(),
                    self.successors[i].position(),
                    self.successors[j].position(),
                )
            // TODO existence of a live host can probably be proven elsewhere as a lemma
    }

    spec fn init(&self) -> bool {
        //TODO
        !self.is_live && self.pending_request.is_none() && self.next_request_id == 0
    }

    spec fn join(
        &self,
        hosts: Map<HostID, Host>,
        contact: HostID,
        id: HostID,
        is_live: bool,
    ) -> Option<Self> {
        // TODO: Decide whether to require predecessor < id < successors[0] on the ring.
        if self.is_live || id != self.id {
            None
        } else {
            match hosts.get(contact) {
                Some(host) => Some(Self {
                    id,
                    is_live,
                    successors: host.successors,
                    predecessor: host.predecessor,
                    pending_request: None,
                    next_request_id: self.next_request_id,
                }),
                None => None,
            }
        }
    }

    spec fn fail(
        &self,
        hosts: Map<HostID, Host>,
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

    spec fn send_request(&self, dst: HostID, msg: Message) -> (Self, Option<Packet>) {
        let next = Self {
            pending_request: Some((dst, msg)),
            next_request_id: self.next_request_id + 1,
            ..*self
        };
        (next, Some(Packet { src: self.id, dst, msg }))
    }

    spec fn stabilize_from_successor_req(&self) -> Option<(Self, Option<Packet>)> {
        if self.is_live && self.pending_request.is_none() && self.successors.len() > 0 {
            Some(self.send_request(
                self.successors[0],
                Message::StabilizeFromSuccessorReq { request_id: self.next_request_id },
            ))
        } else {
            None
        }
    }

    spec fn stabilize_from_successor_response(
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
    spec fn stabilize_from_successor_update(
        &self,
        src: HostID,
        dst: HostID,
        request_id: nat,
        succ_list: Seq<HostID>,
        prdc: HostID,
    ) -> Option<(Self, Option<Packet>)> {
        if self.is_live && dst == self.id
            && self.successors.len() > 0 && src == self.successors[0]
            && succ_list.len() == K
            && self.pending_request == Some((src, Message::StabilizeFromSuccessorReq { request_id }))
        {
            let next = Self {
                successors: seq![src] + succ_list.take((K - 1) as int),
                pending_request: None,
                ..*self
            };
            if between(self.id.position(), prdc.position(), src.position()) {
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

    spec fn stabilize_from_predecessor_response(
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

    spec fn stabilize_from_predecessor_update(
        &self,
        src: HostID,
        dst: HostID,
        request_id: nat,
        succ_list: Seq<HostID>,
    ) -> Option<(Self, Option<Packet>)> {
        if self.is_live && dst == self.id && succ_list.len() == K
            && self.pending_request == Some((src, Message::StabilizeFromPredecessorReq { request_id }))
        {
            let next = Self {
                successors: seq![src] + succ_list.take((K - 1) as int),
                pending_request: None,
                ..*self
            };
            Some((next, Some(Packet { src: self.id, dst: src, msg: Message::RectifyTrigger })))
        } else {
            None
        }
    }

    spec fn rectification_request(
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

    spec fn rectification_response(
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
    spec fn rectification_update(
        &self,
        src: HostID,
        dst: HostID,
        request_id: nat,
        candidate: HostID,
    ) -> Option<Self> {
        if self.is_live && dst == self.id && src == self.predecessor
            && self.pending_request == Some((src, Message::RectifyRequest { request_id, candidate }))
        {
            let predecessor = if between(self.predecessor.position(), candidate.position(), self.id.position()) {
                candidate
            } else {
                self.predecessor
            };
            Some(Self { predecessor, pending_request: None, ..*self })
        } else {
            None
        }
    }

    /// Checks whether an enabled action takes `prev` to `self` with these packets.
    spec fn step(
        &self,
        prev: &Self,
        hosts: Map<HostID, Host>,
        received: Option<Packet>,
        sent: Option<Packet>,
    ) -> bool {
        match (received, sent) {
            (None, None) => {
                prev.fail(hosts, *self) == Some(*self)
                    || (exists |contact: HostID|
                        #[trigger] prev.join(hosts, contact, self.id, self.is_live) == Some(*self))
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

proof fn host_step_preserves_request_sequence(
    prev: Host,
    next: Host,
    hosts: Map<HostID, Host>,
    received: Option<Packet>,
    sent: Option<Packet>,
)
    requires next.step(&prev, hosts, received, sent),
    ensures next.id == prev.id, next.next_request_id >= prev.next_request_id,
{
    if received.is_none() && sent.is_none() && prev.fail(hosts, next) != Some(next) {
        let contact = choose |contact: HostID|
            prev.join(hosts, contact, next.id, next.is_live) == Some(next);
        assert(prev.join(hosts, contact, next.id, next.is_live) == Some(next));
    }
}

proof fn stabilize_from_successor_across_wraparound() {
    let first = HostID { id: 2 };
    let candidate = HostID { id: 0 };
    let second = HostID { id: 5 };
    let third = HostID { id: 8 };
    let last = HostID { id: 11 };
    let host = Host {
        id: HostID { id: 0x7fff_ffff_ffff_ffff },
        is_live: true,
        successors: seq![first, third, last],
        predecessor: last,
        pending_request: None,
        next_request_id: 0,
    };
    let successor = Host {
        id: first,
        is_live: true,
        successors: seq![second, third, last],
        predecessor: candidate,
        pending_request: None,
        next_request_id: 0,
    };

    let (waiting, sent) = host.stabilize_from_successor_req().unwrap();
    let request = sent.unwrap();
    let reply = successor.stabilize_from_successor_response(request.src, request.dst, 0).unwrap();
    assert(waiting.step(&host, Map::empty(), None, Some(request)));
    assert(successor.step(&successor, Map::empty(), Some(request), Some(reply)));
    let (next, sent) = waiting.stabilize_from_successor_update(
        reply.src, reply.dst, 0, successor.successors, successor.predecessor,
    ).unwrap();

    assert(next.successors =~= seq![first, second, third]);
    assert(next.predecessor == host.predecessor);
    assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
    assert(sent == Some(Packet {
        src: host.id,
        dst: candidate,
        msg: Message::StabilizeFromPredecessorReq { request_id: 1 },
    }));
    assert(next.step(&waiting, Map::empty(), Some(reply), sent));
    assert(next.pending_request == Some((candidate, sent.unwrap().msg)));

    let closer = Host { id: candidate, successors: seq![first, second, third], ..successor };
    let follow_up = sent.unwrap();
    let reply = closer.stabilize_from_predecessor_response(
        follow_up.src, follow_up.dst, 1,
    ).unwrap();
    assert(closer.step(&closer, Map::empty(), Some(follow_up), Some(reply)));
    let (stabilized, notification) = next.stabilize_from_predecessor_update(
        reply.src, reply.dst, 1, closer.successors,
    ).unwrap();
    assert(stabilized.successors =~= seq![candidate, first, second]);
    assert(stabilized.pending_request.is_none());
    let trigger = Packet { src: host.id, dst: candidate, msg: Message::RectifyTrigger };
    assert(notification == Some(trigger));
    assert(stabilized.step(&next, Map::empty(), Some(reply), Some(trigger)));

    let successor = Host { predecessor: host.id, ..successor };
    let reply = successor.stabilize_from_successor_response(request.src, request.dst, 0).unwrap();
    let trigger = Packet { src: host.id, dst: successor.id, msg: Message::RectifyTrigger };
    let idle = Host { successors: next.successors, pending_request: None, ..waiting };
    assert(idle.step(&waiting, Map::empty(), Some(reply), Some(trigger)));

    let (waiting_again, sent_again) = idle.stabilize_from_successor_req().unwrap();
    let request_again = sent_again.unwrap();
    assert(waiting_again.step(&idle, Map::empty(), None, Some(request_again)));
    assert(request_again.msg == (Message::StabilizeFromSuccessorReq { request_id: 1 }));
    assert forall |following: Host, outgoing: Option<Packet>|
        !following.step(&waiting_again, Map::empty(), Some(reply), outgoing) by {};
    let reply_again = successor.stabilize_from_successor_response(
        request_again.src, request_again.dst, 1,
    ).unwrap();
    let idle_again = Host { pending_request: None, ..waiting_again };
    assert(idle_again.step(&waiting_again, Map::empty(), Some(reply_again), Some(trigger)));
}

proof fn rectify_dispatch(host: Host, predecessor: Host, candidate: HostID)
    requires
        host.is_live,
        predecessor.is_live,
        host.pending_request.is_none(),
        host.predecessor == predecessor.id,
{
    let trigger = Packet { src: candidate, dst: host.id, msg: Message::RectifyTrigger };
    let request = Packet {
        src: host.id,
        dst: predecessor.id,
        msg: Message::RectifyRequest { request_id: host.next_request_id, candidate },
    };
    let waiting = Host {
        pending_request: Some((request.dst, request.msg)),
        next_request_id: host.next_request_id + 1,
        ..host
    };
    let response = Packet {
        src: predecessor.id,
        dst: host.id,
        msg: Message::RectifyResponse { request_id: host.next_request_id, candidate },
    };
    let predecessor_id = if between(predecessor.id.position(), candidate.position(), host.id.position()) {
        candidate
    } else {
        host.predecessor
    };
    let next = Host { predecessor: predecessor_id, pending_request: None, ..waiting };
    assert(waiting.step(&host, Map::empty(), Some(trigger), Some(request)));
    assert(predecessor.step(&predecessor, Map::empty(), Some(request), Some(response)));
    assert(next.step(&waiting, Map::empty(), Some(response), None));
    let old_position = predecessor.id.position().value;
    let candidate_position = candidate.position().value;
    let host_position = host.id.position().value;
    if old_position > host_position
        && (candidate_position > old_position || candidate_position < host_position)
    {
        assert(next.predecessor == candidate);
    }
    if candidate_position == old_position || candidate_position == host_position {
        assert(next.predecessor == host.predecessor);
    }
    assert(!next.step(&next, Map::empty(), Some(response), None));
    assert(!host.step(&host, Map::empty(), Some(trigger), None));
    assert(!predecessor.step(&predecessor, Map::empty(), Some(request), None));
}

}
