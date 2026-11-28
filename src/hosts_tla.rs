//! Host-local Chord model using verus-tla.
//!
//! Run `cargo verus verify` from the repository root to check this model.

#[cfg(verus_keep_ghost)]
use verus_temporal_logic::action::Action;
use verus_temporal_logic::action::ActionResult;
#[cfg(verus_keep_ghost)]
use verus_temporal_logic::defs::{always, lift_action, lift_state, ActionPred, Execution, TempPred};
use vstd::prelude::*;

verus!{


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

    pub closed spec fn init(&self) -> bool {
        //TODO
        !self.is_live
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

    spec fn fail(&self, hosts: Map<HostID, Host>) -> Option<Self> {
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

    /// Checks whether an action takes `prev` to `self` with these packets.
    pub open spec fn step(
        &self,
        prev: &Self,
        hosts: Map<HostID, Host>,
        received: Option<Packet>,
        sent: Option<Packet>,
    ) -> bool {
        exists |input: HostInput| #[trigger] host_result(*prev, hosts, input)
            == ActionResult::Enabled(*self, sent) && input.received() == received
    }
}

/// A complete input to one host action, including the nondeterministic join choices.
pub enum HostInput {
    Join { contact: HostID, id: HostID, is_live: bool },
    Fail,
    Stabilize,
    Receive(Packet),
}

impl HostInput {
    pub open spec fn received(self) -> Option<Packet> {
        match self {
            Self::Receive(packet) => Some(packet),
            _ => None,
        }
    }
}

pub type HostActionResult = ActionResult<Host, Option<Packet>>;

/// Computes the next host state and optional outgoing packet for a single input.
pub closed spec fn host_result(
    host: Host,
    hosts: Map<HostID, Host>,
    input: HostInput,
) -> HostActionResult {
    // The input already identifies the move. Evaluate that action directly.
    let action = host_action();
    if (action.precondition)((hosts, input), host) {
        let (next, sent) = (action.transition)((hosts, input), host);
        ActionResult::Enabled(next, sent)
    } else {
        ActionResult::Disabled
    }
}

pub closed spec fn host_action() -> Action<Host, (Map<HostID, Host>, HostInput), Option<Packet>> {
    Action {
        precondition: |(hosts, input): (Map<HostID, Host>, HostInput), host: Host|
            apply_input(host, hosts, input).is_some(),
        transition: |(hosts, input): (Map<HostID, Host>, HostInput), host: Host|
            apply_input(host, hosts, input).unwrap_or((host, None)),
    }
}

spec fn apply_input(
    host: Host,
    hosts: Map<HostID, Host>,
    input: HostInput,
) -> Option<(Host, Option<Packet>)> {
    match input {
        HostInput::Join { contact, id, is_live } => match Host::join(hosts, contact, id, is_live) {
            Some(next) => Some((next, None)),
            None => None,
        },
        HostInput::Fail => match host.fail(hosts) {
            Some(next) => Some((next, None)),
            None => None,
        },
        HostInput::Stabilize => send(host, host.stabilize_from_successor_req()),
        HostInput::Receive(Packet { src, dst, msg }) => match msg {
            Message::StabilizeFromSuccessorReq =>
                send(host, host.stabilize_from_successor_response(src, dst)),
            Message::StabilizeFromSuccessorReply { succ_list, prdc } =>
                host.stabilize_from_successor_update(src, dst, succ_list, prdc),
            Message::RectifyTrigger => send(host, host.rectification_request(src, dst)),
            Message::RectifyRequest { candidate } =>
                send(host, host.rectification_response(src, dst, candidate)),
            Message::RectifyResponse { candidate } =>
                match host.rectification_update(src, dst, candidate) {
                    Some(next) => Some((next, None)),
                    None => None,
                },
            _ => None,
        },
    }
}

spec fn send(host: Host, packet: Option<Packet>) -> Option<(Host, Option<Packet>)> {
    match packet {
        Some(packet) => Some((host, Some(packet))),
        None => None,
    }
}

/// Host-state transitions under a fixed environment snapshot, including stuttering.
/// The temporal predicate observes host state. Use `Host::step` to inspect packet I/O.
pub open spec fn next(hosts: Map<HostID, Host>) -> ActionPred<Host> {
    |host: Host, following: Host| host == following
        || exists |input: HostInput| match #[trigger] host_result(host, hosts, input) {
            ActionResult::Enabled(next, _) => following == next,
            ActionResult::Disabled => false,
        }
}

/// An execution starts with a non-live host and follows the host-state transitions.
pub open spec fn temporal_spec(hosts: Map<HostID, Host>) -> TempPred<Host> {
    lift_state(|host: Host| host.init()).and(always(lift_action(next(hosts))))
}

proof fn idle_execution_satisfies_temporal_spec(host: Host, hosts: Map<HostID, Host>)
    requires host.init(),
{
    let execution = Execution { nat_to_state: |_: nat| host };
    let transition = lift_action(next(hosts));
    assert forall |offset: nat| #[trigger] transition.satisfied_by(execution.suffix(offset)) by {
        assert(execution.suffix(offset).head() == execution.suffix(offset).head_next());
    };
    assert(temporal_spec(hosts).satisfied_by(execution));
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
    assert(host_result(host, Map::empty(), HostInput::Stabilize)
        == ActionResult::Enabled(host, Some(request)));
    assert(host_result(successor, Map::empty(), HostInput::Receive(request))
        == ActionResult::Enabled(successor, Some(reply)));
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
    assert(host_result(host, Map::empty(), HostInput::Receive(reply))
        == ActionResult::Enabled(next, sent));
    assert(next.step(&host, Map::empty(), Some(reply), sent));

    let successor = Host { predecessor: host.id, ..successor };
    let reply = successor.stabilize_from_successor_response(request.src, request.dst).unwrap();
    let trigger = Packet { src: host.id, dst: successor.id, msg: Message::RectifyTrigger };
    assert(host_result(host, Map::empty(), HostInput::Receive(reply))
        == ActionResult::Enabled(next, Some(trigger)));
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
    assert(host_result(host, Map::empty(), HostInput::Receive(trigger))
        == ActionResult::Enabled(host, Some(request)));
    assert(host_result(predecessor, Map::empty(), HostInput::Receive(request))
        == ActionResult::Enabled(predecessor, Some(response)));
    assert(host_result(host, Map::empty(), HostInput::Receive(response))
        == ActionResult::Enabled(next, None));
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
