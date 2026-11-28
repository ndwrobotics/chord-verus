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
    StabilizeFromSuccessorReq,
    StabilizeFromSuccessorReply{succ_list: Seq<HostID>, prdc: HostID},
    StabilizeFromPredecessorReq,
    StabilizeFromPredecessorReply{succ_list: Seq<HostID>},
    RectifyTrigger,
    RectifyRequest { candidate: HostID },
    RectifyResponse { candidate: HostID },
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
        self.is_live == false
    }

    spec fn join(
        hosts: Map<HostID, Host>,
        contact: HostID,
        id: HostID,
        is_live: bool,
    ) -> Option<Self> {
        // TODO: Decide whether to require predecessor < id < successors[0] on the ring.
        match hosts.get(contact) {
            Some(host) => Some(Self {
                id,
                is_live,
                successors: host.successors,
                predecessor: host.predecessor,
            }),
            None => None,
        }
    }

    spec fn fail(
        &self,
        hosts: Map<HostID, Host>,
        prev: Self
    ) -> Option<Self> {
        let next = Self {
            is_live: false,
            ..*self
        };
        if next.valid_successors(hosts) {
            Some(next)
        } else {
            None
        }
    }

    spec fn stabilize_from_successor_req(&self) -> Option<Packet> {
        if self.is_live && self.successors.len() > 0 {
            Some(Packet {
                src: self.id,
                dst: self.successors[0],
                msg: Message::StabilizeFromSuccessorReq,
            })
        } else {
            None
        }
    }

    spec fn stabilize_from_successor_response(
        &self,
        src: HostID,
        dst: HostID,
    ) -> Option<Packet> {
        if self.is_live && dst == self.id {
            Some(Packet {
                src: self.id,
                dst: src,
                msg: Message::StabilizeFromSuccessorReply {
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
        succ_list: Seq<HostID>,
        prdc: HostID,
    ) -> Option<(Self, Option<Packet>)> {
        if self.is_live && dst == self.id
            && self.successors.len() > 0 && src == self.successors[0]
            && succ_list.len() == K
        {
            let next = Self {
                successors: seq![src] + succ_list.take((K - 1) as int),
                ..*self
            };
            let sent = if between(self.id.position(), prdc.position(), src.position()) {
                Packet {
                    src: self.id,
                    dst: prdc,
                    msg: Message::StabilizeFromPredecessorReq,
                }
            } else {
                Packet { src: self.id, dst: src, msg: Message::RectifyTrigger }
            };
            Some((next, Some(sent)))
        } else {
            None
        }
    }

    spec fn rectification_request(
        &self,
        candidate: HostID,
        dst: HostID,
    ) -> Option<Packet> {
        if self.is_live && dst == self.id {
            Some(Packet {
                src: self.id,
                dst: self.predecessor,
                msg: Message::RectifyRequest { candidate },
            })
        } else {
            None
        }
    }

    spec fn rectification_response(
        &self,
        src: HostID,
        dst: HostID,
        candidate: HostID,
    ) -> Option<Packet> {
        if self.is_live && dst == self.id {
            Some(Packet { src: self.id, dst: src, msg: Message::RectifyResponse { candidate } })
        } else {
            None
        }
    }

    /// Consumes the reply from the current predecessor and adopts a strictly closer candidate.
    spec fn rectification_update(
        &self,
        src: HostID,
        dst: HostID,
        candidate: HostID,
    ) -> Option<Self> {
        if self.is_live && dst == self.id && src == self.predecessor {
            if between(self.predecessor.position(), candidate.position(), self.id.position()) {
                Some(Self { predecessor: candidate, ..*self })
            } else {
                Some(*self)
            }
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
                        #[trigger] Self::join(hosts, contact, self.id, self.is_live) == Some(*self))
            },
            (None, Some(packet)) => {
                self.eq(prev) && prev.stabilize_from_successor_req() == Some(packet)
            },
            (Some(Packet { src, dst, msg }), _) => match msg {
                Message::StabilizeFromSuccessorReq => {
                    self.eq(prev) && sent.is_some()
                        && prev.stabilize_from_successor_response(src, dst) == sent
                },
                Message::StabilizeFromSuccessorReply { succ_list, prdc } => {
                    prev.stabilize_from_successor_update(src, dst, succ_list, prdc)
                        == Some((*self, sent))
                },
                Message::RectifyTrigger => {
                    self.eq(prev) && sent.is_some()
                        && prev.rectification_request(src, dst) == sent
                },
                Message::RectifyRequest { candidate } => {
                    self.eq(prev) && sent.is_some()
                        && prev.rectification_response(src, dst, candidate) == sent
                },
                Message::RectifyResponse { candidate } => {
                    sent.is_none() && prev.rectification_update(src, dst, candidate) == Some(*self)
                },
                _ => false,
            },
        }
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
    };
    let successor = Host {
        id: first,
        is_live: true,
        successors: seq![second, third, last],
        predecessor: candidate,
    };

    let request = host.stabilize_from_successor_req().unwrap();
    let reply = successor.stabilize_from_successor_response(request.src, request.dst).unwrap();
    assert(successor.step(&successor, Map::empty(), Some(request), Some(reply)));
    let (next, sent) = host.stabilize_from_successor_update(
        reply.src, reply.dst, successor.successors, successor.predecessor,
    ).unwrap();

    assert(next.successors =~= seq![first, second, third]);
    assert(next.predecessor == host.predecessor);
    assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
    assert(sent == Some(Packet {
        src: host.id,
        dst: candidate,
        msg: Message::StabilizeFromPredecessorReq,
    }));
    assert(next.step(&host, Map::empty(), Some(reply), sent));

    let successor = Host { predecessor: host.id, ..successor };
    let reply = successor.stabilize_from_successor_response(request.src, request.dst).unwrap();
    let trigger = Packet { src: host.id, dst: successor.id, msg: Message::RectifyTrigger };
    assert(next.step(&host, Map::empty(), Some(reply), Some(trigger)));
}

proof fn rectify_dispatch(host: Host, predecessor: Host, candidate: HostID)
    requires
        host.is_live,
        predecessor.is_live,
        host.predecessor == predecessor.id,
{
    let trigger = Packet { src: candidate, dst: host.id, msg: Message::RectifyTrigger };
    let request = Packet {
        src: host.id,
        dst: predecessor.id,
        msg: Message::RectifyRequest { candidate },
    };
    let response = Packet {
        src: predecessor.id,
        dst: host.id,
        msg: Message::RectifyResponse { candidate },
    };
    let next = if between(predecessor.id.position(), candidate.position(), host.id.position()) {
        Host { predecessor: candidate, ..host }
    } else {
        host
    };
    assert(host.step(&host, Map::empty(), Some(trigger), Some(request)));
    assert(predecessor.step(&predecessor, Map::empty(), Some(request), Some(response)));
    assert(next.step(&host, Map::empty(), Some(response), None));
    let old_position = predecessor.id.position().value;
    let candidate_position = candidate.position().value;
    let host_position = host.id.position().value;
    if old_position > host_position
        && (candidate_position > old_position || candidate_position < host_position)
    {
        assert(next.predecessor == candidate);
    }
    if candidate_position == old_position || candidate_position == host_position {
        assert(next == host);
    }
    if next.predecessor != predecessor.id {
        assert(!next.step(&next, Map::empty(), Some(response), None));
    }
    assert(!host.step(&host, Map::empty(), Some(trigger), None));
    assert(!predecessor.step(&predecessor, Map::empty(), Some(request), None));
}

}
