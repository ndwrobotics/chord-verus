//! Bounded progress of the serial maintenance turns from a four-node bootstrap.

use super::{Outcome, Runner, BOOTSTRAP_SIZE};
use crate::system::{CompletedRounds, FiniteExecution};
#[cfg(verus_keep_ghost)]
use super::{CounterExhausted, Event, Packet as ExecutablePacket, Work};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::{
    hosts::{HostState, Message, Packet},
    ring::{between, HostID},
    system::{SpecState, SystemAction},
};

verus! {

pub(crate) const MAX_TURN_STEPS: usize = 9;
pub(crate) const MAX_ROUND_STEPS: usize = BOOTSTRAP_SIZE * MAX_TURN_STEPS;

// These phases describe work already present in the scheduler. Only the
// scheduler chooses and executes the next event.
ghost enum Turn {
    Start,
    Deliver { index: usize },
    Timeout { index: usize },
    Done,
}

pub(super) open spec fn clockwise(id: HostID) -> Seq<HostID> {
    seq![
        HostID { value: ((id.value + 1) % 4) as u64 },
        HostID { value: ((id.value + 2) % 4) as u64 },
        HostID { value: ((id.value + 3) % 4) as u64 },
    ]
}

spec fn ring_layout(state: SpecState) -> bool {
    forall |id: HostID| #[trigger] state.host_states.contains_key(id) == (id.value < 4)
        && (id.value < 4 ==> {
            let host = state.host_states.index(id);
            host.is_live && host.id == id && host.successors == clockwise(id)
                && host.predecessor.well_formed()
        })
}

spec fn fresh_triggers(state: SpecState) -> bool {
    forall |id: HostID, src: HostID, number: nat|
        state.is_member(id) && state.is_member(src)
        && #[trigger] state.host_states.index(id).handled_rectify_trigger((src, number))
        ==> number < state.host_states.index(src).next_request_id
}

spec fn pending_only(state: SpecState, pending: Option<(HostID, HostID, Message)>) -> bool {
    forall |id: HostID| #[trigger] state.is_member(id) ==> state.host_states.index(id).pending_request
        == match pending {
            Some((owner, peer, msg)) if id == owner => Some((peer, msg)),
            _ => None,
        }
}

spec fn packet_pending(packet: Packet) -> Option<(HostID, HostID, Message)> {
    match packet.msg {
        Message::StabilizeFromSuccessorReq { .. } | Message::StabilizeFromPredecessorReq { .. }
            | Message::RectifyRequest { .. } => Some((packet.src, packet.dst, packet.msg)),
        Message::StabilizeFromSuccessorReply { request_id, .. } =>
            Some((packet.dst, packet.src, Message::StabilizeFromSuccessorReq { request_id })),
        Message::RectifyResponse { request_id, candidate } =>
            Some((packet.dst, packet.src, Message::RectifyRequest { request_id, candidate })),
        _ => None,
    }
}

spec fn packet_ready(state: SpecState, packet: Packet) -> bool {
    let src = state.host_states.index(packet.src);
    let dst = state.host_states.index(packet.dst);
    state.is_member(packet.src) && pending_only(state, packet_pending(packet))
        && match packet.msg {
            Message::StabilizeFromSuccessorReq { .. } => packet.dst == src.successors[0],
            Message::StabilizeFromSuccessorReply { succ_list, prdc, .. } =>
                state.is_member(packet.dst) && packet.src == dst.successors[0]
                    && succ_list == src.successors && prdc == src.predecessor,
            Message::StabilizeFromPredecessorReq { .. } =>
                !state.is_member(packet.dst) && between(packet.src, packet.dst, src.successors[0]),
            Message::RectifyTrigger { trigger_id } =>
                packet.dst == src.successors[0] && !dst.handled_rectify_trigger((packet.src, trigger_id))
                    && trigger_id < src.next_request_id,
            Message::RectifyRequest { candidate, .. } =>
                packet.dst == src.predecessor && state.is_member(candidate),
            Message::RectifyResponse { candidate, .. } =>
                state.is_member(packet.dst) && packet.src == dst.predecessor && state.is_member(candidate),
            _ => false,
        }
}

// A bound on the scheduler steps left in the turn. The longest path
// drops both a stabilization query and a rectification query to absent peers.
spec fn remaining(turn: Turn, sent: Seq<ExecutablePacket>) -> nat {
    match turn {
        Turn::Start => MAX_TURN_STEPS as nat,
        Turn::Deliver { index } => match sent[index as int].model().msg {
            Message::StabilizeFromSuccessorReq { .. } => 8,
            Message::StabilizeFromSuccessorReply { .. } => 7,
            Message::StabilizeFromPredecessorReq { .. } => 6,
            Message::RectifyTrigger { .. } => 4,
            Message::RectifyRequest { .. } => 3,
            Message::RectifyResponse { .. } => 1,
            _ => 0,
        },
        Turn::Timeout { index } => if sent[index as int].model().msg is StabilizeFromPredecessorReq { 5 } else { 1 },
        Turn::Done => 0,
    }
}

proof fn clockwise_neighbors(id: HostID, candidate: HostID)
    requires id.value < 4, candidate.value < 4,
    ensures
        clockwise(id)[0].value < 4,
        !between(id, candidate, clockwise(id)[0]),
        seq![clockwise(id)[0]] + clockwise(clockwise(id)[0]).take(2) == clockwise(id),
{
    broadcast use vstd::seq::group_seq_axioms;
    if id.value == 0 {} else if id.value == 1 {} else if id.value == 2 {} else {}
    assert(seq![clockwise(id)[0]] + clockwise(clockwise(id)[0]).take(2) =~= clockwise(id));
}

proof fn update_layout(
    before: SpecState, after: SpecState, id: HostID, next: HostState,
    pending: Option<(HostID, HostID, Message)>, added: Option<(HostID, nat)>, budget: nat,
)
    requires
        ring_layout(before), fresh_triggers(before), before.is_member(id), budget > 0,
        forall |peer: HostID| #[trigger] before.is_member(peer) ==>
            before.host_states.index(peer).next_request_id + budget <= u64::MAX,
        after.host_states == before.host_states.insert(id, next),
        next.id == id, next.is_live, next.successors == clockwise(id), next.predecessor.well_formed(),
        before.host_states.index(id).next_request_id <= next.next_request_id
            <= before.host_states.index(id).next_request_id + 1,
        next.handled_rectify_triggers == match added {
            Some(trigger) => before.host_states.index(id).handled_rectify_triggers.insert(trigger),
            None => before.host_states.index(id).handled_rectify_triggers,
        },
        added matches Some((src, number)) ==> before.is_member(src)
            && number < before.host_states.index(src).next_request_id,
        forall |peer: HostID| #[trigger] before.is_member(peer) ==>
            (if peer == id { next } else { before.host_states.index(peer) }).pending_request
                == match pending {
                    Some((owner, dst, msg)) if peer == owner => Some((dst, msg)),
                    _ => None,
                },
    ensures
        ring_layout(after), fresh_triggers(after), pending_only(after, pending),
        forall |peer: HostID| #[trigger] after.is_member(peer) ==>
            after.host_states.index(peer).next_request_id + (budget - 1) <= u64::MAX,
{
    broadcast use vstd::map::group_map_lemmas;
    broadcast use vstd::set::group_set_lemmas;
    assert forall |peer: HostID| #[trigger] after.host_states.contains_key(peer) == (peer.value < 4)
        && (peer.value < 4 ==> {
            let host = after.host_states.index(peer);
            host.is_live && host.id == peer && host.successors == clockwise(peer)
                && host.predecessor.well_formed()
        }) by {
        assert(before.host_states.contains_key(peer) == (peer.value < 4));
    };
    assert forall |peer: HostID| #[trigger] after.is_member(peer) implies
        after.host_states.index(peer).next_request_id + (budget - 1) <= u64::MAX
        && before.host_states.index(peer).next_request_id <= after.host_states.index(peer).next_request_id
        && (after.host_states.index(peer).pending_request == match pending {
            Some((owner, dst, msg)) if peer == owner => Some((dst, msg)),
            _ => None,
        }) by {
        assert(before.host_states.contains_key(peer));
        assert(before.is_member(peer));
    };
    assert forall |peer: HostID, src: HostID, number: nat|
        #[trigger] after.host_states.index(peer).handled_rectify_trigger((src, number))
        && after.is_member(peer) && after.is_member(src)
        implies number < after.host_states.index(src).next_request_id by {
        assert(before.is_member(peer) && before.is_member(src));
        if peer != id || added != Some((src, number)) {
            assert(before.host_states.index(peer).handled_rectify_trigger((src, number)));
        }
    };
}

/// Every send in the segment is served on the next edge, except a send
/// still waiting for that edge in a partial turn.
pub(crate) open spec fn served(
    actions: Seq<SystemAction>, dropped: Map<nat, nat>, start: nat, waiting: Option<nat>,
) -> bool {
    forall |send: int| start <= send < actions.len()
        && #[trigger] actions[send].sent_packet().is_some() && waiting != Some(send as nat)
        ==> send + 1 < actions.len()
            && (actions[send + 1].dispatches_send(send as nat)
                || dropped.get((send + 1) as nat) == Some(send as nat))
}

/// An ignored delivery to an absent peer is a protocol stutter with a scheduler discard.
pub(crate) open spec fn valid_drops(actions: Seq<SystemAction>, drops: Map<nat, nat>, state: SpecState) -> bool {
    forall |at: nat| drops.contains_key(at) ==> {
        let send = #[trigger] drops.index(at);
        send < at < actions.len() && actions[at as int] == SystemAction::Stutter
            && (actions[send as int].sent_packet() matches Some(packet) && !state.is_member(packet.dst))
    }
}

proof fn record_drops(
    previous: Seq<SystemAction>, actions: Seq<SystemAction>, state: SpecState,
    drops: Map<nat, nat>, dropped: Option<nat>,
) -> (updated: Map<nat, nat>)
    requires
        valid_drops(previous, drops, state),
        actions.len() == previous.len() + 1,
        actions.take(previous.len() as int) == previous,
        dropped matches Some(send) ==> send < previous.len()
            && actions.last() == SystemAction::Stutter
            && (previous[send as int].sent_packet() matches Some(packet) && !state.is_member(packet.dst)),
    ensures
        valid_drops(actions, updated, state),
        forall |at: nat| at < previous.len() ==> #[trigger] updated.get(at) == drops.get(at),
        dropped matches Some(send) ==> updated.get(previous.len()) == Some(send),
{
    broadcast use vstd::map::group_map_lemmas;
    broadcast use vstd::seq::group_seq_axioms;
    let updated = match dropped {
        Some(send) => drops.insert(previous.len(), send),
        None => drops,
    };
    assert forall |at: nat| updated.contains_key(at) implies ({
        let send = #[trigger] updated.index(at);
        send < at < actions.len() && actions[at as int] == SystemAction::Stutter
            && (actions[send as int].sent_packet() matches Some(packet) && !state.is_member(packet.dst))
    }) by {
        let send = updated.index(at);
        assert(actions[send as int] == previous[send as int]);
        if at == previous.len() {
            assert(actions[at as int] == actions.last());
        } else {
            assert(actions[at as int] == previous[at as int]);
        }
    };
    updated
}

impl FiniteExecution {
    #[verifier::opaque]
    spec fn extends_trace(self, prefix: Self, actions: Seq<SystemAction>, state: SpecState) -> bool {
        self.is_valid() && self.membership_is_stable()
            && self.actions == actions && self.states.last() == state
            && prefix.states.len() <= self.states.len()
            && self.states.take(prefix.states.len() as int) == prefix.states
    }

    proof fn extends_trace_transitively(
        self, middle: Self, prefix: Self, actions: Seq<SystemAction>, state: SpecState,
        middle_actions: Seq<SystemAction>, middle_state: SpecState,
    )
        requires
            self.extends_trace(middle, actions, state),
            middle.extends_trace(prefix, middle_actions, middle_state),
        ensures self.extends_trace(prefix, actions, state),
    {
        reveal(FiniteExecution::extends_trace);
        broadcast use vstd::seq::group_seq_axioms;
        assert(prefix.states.len() <= middle.states.len() <= self.states.len());
        assert(self.states.take(prefix.states.len() as int) =~= prefix.states);
    }
}

impl Runner {
    #[verifier::opaque]
    spec fn records_step(&self, before: &Self) -> bool {
        let actions = before.actions();
        let action = self.actions().last();
        self.actions() == actions.push(action)
            && self.model().same_membership(before.model())
            && self.model().next_non_join_with_current_replies(before.model())
            && self.model().next_with_action(before.model(), action)
            && action.has_valid_origin(actions.len(), |t: nat| actions[t as int])
    }

    proof fn extend_turn_trace(&self, before: &Self, trace: FiniteExecution, prefix: FiniteExecution)
        -> (extended: FiniteExecution)
        requires
            self.records_step(before),
            trace.extends_trace(prefix, before.actions(), before.model()),
        ensures extended.extends_trace(prefix, self.actions(), self.model()),
    {
        reveal(Runner::records_step);
        reveal(FiniteExecution::extends_trace);
        broadcast use vstd::seq::group_seq_axioms;
        let extended = trace.append(self.model(), self.actions().last());
        assert(extended.states.take(prefix.states.len() as int) =~= prefix.states);
        extended
    }

    spec fn storage_ready(&self, budget: nat) -> bool {
        forall |id: HostID| #[trigger] self.model().is_member(id) ==>
            self.model().host_states.index(id).next_request_id + budget <= u64::MAX
    }

    spec fn initial_queue(&self, retired: nat) -> bool {
        retired <= self.queue@.len()
            && (forall |i: int| 0 <= i < retired ==> #[trigger] self.retired(i))
    }

    spec fn timer_at(&self, i: int, packet: ExecutablePacket) -> bool {
        self.queue@[i] matches Work::Timeout(timer) && Self::timer_matches(timer, packet)
            && self.driver.timer_current(timer)
    }

    #[verifier::opaque]
    spec fn turn_state(&self, turn: Turn, retired: nat) -> bool {
        let sent = self.driver.sent_packets();
        let state = self.model();
        self.valid() && ring_layout(state) && fresh_triggers(state) && self.initial_queue(retired)
            && match turn {
                Turn::Start | Turn::Done => self.immediate_reply.is_none()
                    && self.queue@.len() == retired && pending_only(state, None),
                Turn::Deliver { index } => {
                    let packet = sent[index as int];
                    let msg = packet.model().msg;
                    index + 1 == sent.len() && packet_ready(state, packet.model())
                        && if msg is StabilizeFromSuccessorReply {
                            retired == 0 && self.immediate_reply == Some(index) && self.queue@.len() == 1
                                && self.timer_at(0, sent[index as int - 1])
                                && index > 0
                                && packet_pending(sent[index as int - 1].model()) == packet_pending(packet.model())
                                && sent[index as int - 1].model().msg is StabilizeFromSuccessorReq
                        } else if msg is RectifyResponse {
                            retired == 0 && self.immediate_reply.is_none() && self.queue@.len() == 2
                                && self.timer_at(0, sent[index as int - 1])
                                && index > 0
                                && packet_pending(sent[index as int - 1].model()) == packet_pending(packet.model())
                                && sent[index as int - 1].model().msg is RectifyRequest
                                && self.queue@[1] == Work::Deliver { sent_index: index }
                        } else {
                            self.immediate_reply.is_none()
                                && self.queue@[retired as int] == Work::Deliver { sent_index: index }
                                && if msg.query_id().is_some() {
                                    self.queue@.len() == retired + 2 && self.timer_at(retired as int + 1, packet)
                                } else {
                                    self.queue@.len() == retired + 1
                                }
                        }
                },
                Turn::Timeout { index } => {
                    let packet = sent[index as int];
                    index + 1 == sent.len() && packet_ready(state, packet.model())
                        && (packet.model().msg is StabilizeFromPredecessorReq || packet.model().msg is RectifyRequest)
                        && !state.is_member(packet.dst) && retired == 0
                        && self.immediate_reply.is_none() && self.queue@.len() == 1 && self.timer_at(0, packet)
                },
            }
    }
    spec fn chosen(&self, retired: nat) -> (HostID, Event) {
        if let Some(index) = self.immediate_reply {
            (self.driver.sent_packets()[index as int].dst, Event::Deliver { sent_index: index })
        } else if let Some((_, id, event)) = self.planned_work(retired) {
            (id, event)
        } else {
            (HostID { value: self.next_host as u64 }, Event::Stabilize)
        }
    }

    proof fn select_turn(&self, turn: Turn, retired: nat)
        requires self.turn_state(turn, retired), !(turn is Done),
        ensures
            self.valid(),
            self.immediate_reply.is_none() ==> self.scan_plan(retired),
            turn matches Turn::Deliver { index } ==> index < self.driver.sent_packets().len(),
            match turn {
                Turn::Start => self.chosen(retired) == (HostID { value: self.next_host as u64 }, Event::Stabilize),
                Turn::Deliver { index } => self.chosen(retired) == (
                    self.driver.sent_packets()[index as int].dst, Event::Deliver { sent_index: index },
                ),
                Turn::Timeout { index } => {
                    let packet = self.driver.sent_packets()[index as int];
                    let (id, event) = self.chosen(retired);
                    id == packet.src && (event matches Event::Timeout { request_id }
                        && packet.model().query_id() == Some(request_id as nat))
                },
                Turn::Done => false,
            },
    {
        reveal(Runner::turn_state);
        broadcast use vstd::seq::group_seq_axioms;
        let state = self.model();
        match turn {
            Turn::Start => {},
            Turn::Deliver { index } => {
                let packet = self.driver.sent_packets()[index as int];
                let model = packet.model();
                assert(state.host_states.contains_key(model.dst) == (model.dst.value < 4));
                if model.msg is RectifyResponse {
                    let old = self.driver.sent_packets()[index as int - 1];
                    assert(self.queue@[0] matches Work::Timeout(timer) && timer.peer == old.dst);
                    assert(old.dst == model.src);
                    assert(state.is_member(model.src));
                } else if model.msg is RectifyTrigger {
                    assert(state.is_member(model.dst));
                    assert(state.host_states.index(model.dst).pending_request.is_none());
                    assert(!self.driver.deferred(packet));
                }
            },
            Turn::Timeout { index } => {},
            Turn::Done => {},
        }
    }

    spec fn next_turn(turn: Turn, result: Result<Outcome, CounterExhausted>) -> Turn {
        match result {
            Ok(Outcome::Applied { sent_index: Some(index) }) => Turn::Deliver { index },
            Ok(Outcome::Applied { sent_index: None }) => Turn::Done,
            _ => match turn {
                Turn::Deliver { index } => Turn::Timeout { index },
                _ => Turn::Done,
            },
        }
    }

    spec fn retired_after(&self, turn: Turn) -> nat {
        if let Turn::Deliver { index } = turn {
            let msg = self.driver.sent_packets()[index as int].model().msg;
            if msg is StabilizeFromSuccessorReply || msg is RectifyResponse { 1 } else { 0 }
        } else {
            0
        }
    }

    #[verifier::opaque]
    spec fn next_is_ready(
        &self, before: &Self, turn: Turn, retired: nat, result: Result<Outcome, CounterExhausted>,
    ) -> bool {
        let (id, event) = before.chosen(retired);
        let queue = before.queue@.skip(retired as int);
        self.driver.completes(&before.driver, id, event, result)
            && self.driver.sent_packets().take(before.driver.sent_packets().len() as int) == before.driver.sent_packets()
            && match result {
                Ok(Outcome::Applied { sent_index: Some(index) }) =>
                    index == before.driver.sent_packets().len() && self.driver.sent_packets().len() == index + 1,
                _ => self.driver.sent_packets() == before.driver.sent_packets() && self.model() == before.model()
                    || matches!(result, Ok(Outcome::Applied { sent_index: None }))
                        && self.driver.sent_packets() == before.driver.sent_packets(),
            }
            && (result is Ok ==> if before.immediate_reply.is_some() {
                self.after_selection(before.queue@, before.next_host, result)
            } else if let Some((position, _, _)) = before.planned_work(retired) {
                self.after_selection(queue.remove(position as int), before.next_host, result)
            } else {
                self.after_selection(queue, ((before.next_host + 1) % 4) as usize, result)
            })
    }

    #[verifier::rlimit(45)]

    proof fn advance_turn(
        &self, before: &Self, turn: Turn, retired: nat, budget: nat,
        result: Result<Outcome, CounterExhausted>,
    )
        requires
            before.turn_state(turn, retired), !(turn is Done), budget > 0, before.storage_ready(budget),
            self.valid(), self.next_is_ready(before, turn, retired, result),
        ensures
            result is Ok,
            self.turn_state(Self::next_turn(turn, result), before.retired_after(turn)),
            remaining(Self::next_turn(turn, result), self.driver.sent_packets())
                < remaining(turn, before.driver.sent_packets()),
            self.storage_ready((budget - 1) as nat),
            matches!(result, Ok(Outcome::Ignored)) ==> !before.model().is_member(before.chosen(retired).0),
            turn is Start ==> matches!(result, Ok(Outcome::Applied { sent_index: Some(_) })),
            forall |id: HostID| #[trigger] self.model().is_member(id) ==>
                before.model().is_member(id) && self.model().host_states.index(id).next_request_id
                    <= before.model().host_states.index(id).next_request_id + 1,
    {
        reveal(Runner::turn_state);
        reveal(Runner::next_is_ready);
        broadcast use vstd::seq::group_seq_axioms;
        broadcast use vstd::map::group_map_lemmas;
        let state = before.model();
        let after = self.model();
        let sent = before.driver.sent_packets();
        let (id, event) = before.chosen(retired);
        before.select_turn(turn, retired);
        let transition = before.driver.transition(id, event);
        let pending = match turn {
            Turn::Start => None,
            Turn::Deliver { index } | Turn::Timeout { index } => packet_pending(sent[index as int].model()),
            Turn::Done => None,
        };
        let ghost_packet = match turn {
            Turn::Deliver { index } | Turn::Timeout { index } => sent[index as int].model(),
            _ => arbitrary(),
        };
        let added = match (turn, ghost_packet.msg) {
            (Turn::Deliver { .. }, Message::RectifyTrigger { trigger_id }) => Some((ghost_packet.src, trigger_id)),
            _ => None,
        };
        if !state.is_member(id) {
            assert(turn is Deliver);
            assert(ghost_packet.msg is StabilizeFromPredecessorReq || ghost_packet.msg is RectifyRequest);
            assert(matches!(result, Ok(Outcome::Ignored)));
            assert(after == state);
            let index = sent.len() - 1;
            assert(self.queue@ =~= before.queue@.skip(retired as int + 1));
            assert(self.timer_at(0, sent[index as int]));
            return;
        }

        let actor = state.host_states.index(id);
        assert(actor.pending_request == match pending {
            Some((owner, peer, msg)) if owner == id => Some((peer, msg)),
            _ => None,
        });
        match turn {
            Turn::Start => {
                clockwise_neighbors(id, id);
                assert(transition == actor.stabilize_from_successor_req());
            },
            Turn::Deliver { index } => {
                let packet = sent[index as int].model();
                match packet.msg {
                    Message::StabilizeFromSuccessorReq { .. } => {},
                    Message::StabilizeFromSuccessorReply { prdc, .. } => {
                        clockwise_neighbors(id, id);
                        if state.is_member(prdc) {
                            clockwise_neighbors(id, prdc);
                        }
                        assert(!state.is_member(prdc) || !between(id, prdc, actor.successors[0]));
                    },
                    Message::RectifyTrigger { .. } => {},
                    Message::RectifyRequest { .. } => {},
                    Message::RectifyResponse { .. } => {
                        assert(state.is_member(packet.src));
                    },
                    _ => {},
                }
            },
            Turn::Timeout { index } => {
                assert(transition == actor.handle_timeout(state.host_states));
            },
            Turn::Done => {},
        }
        assert(transition.is_some());
        let (next, outgoing) = transition.unwrap();
        assert(next.next_request_id <= u64::MAX);
        assert(self.model().host_states == state.host_states.insert(id, next));
        let new_pending = if let Some(packet) = outgoing { packet_pending(packet) } else { None };
        assert forall |peer: HostID| #[trigger] state.is_member(peer) implies
            (if peer == id { next } else { state.host_states.index(peer) }).pending_request
                == match new_pending {
                    Some((owner, dst, msg)) if peer == owner => Some((dst, msg)),
                    _ => None,
                } by {
            assert(pending_only(state, pending));
        };
        assert(next.predecessor.well_formed()) by {
            assert((1u64 << crate::ring::M) == 0x8000_0000_0000_0000u64) by (bit_vector);
            if let Message::RectifyRequest { candidate, .. } | Message::RectifyResponse { candidate, .. } = ghost_packet.msg {
                if !(turn is Start) {
                    assert(state.is_member(candidate));
                    assert(state.host_states.contains_key(candidate));
                    assert(candidate.value < 4);
                }
            }
        };
        update_layout(state, after, id, next, new_pending, added, budget);
        let next_turn = Self::next_turn(turn, result);
        let new_retired = before.retired_after(turn);
        if let Some(packet) = outgoing {
            assert(result matches Ok(Outcome::Applied { sent_index: Some(index) })
                && self.driver.sent_packets()[index as int].model() == packet);
            if let Message::RectifyTrigger { trigger_id } = packet.msg {
                let target = after.host_states.index(packet.dst);
                assert(target.handled_rectify_triggers == state.host_states.index(packet.dst).handled_rectify_triggers);
                assert(!target.handled_rectify_trigger((packet.src, trigger_id))) by {
                    assert(state.is_member(packet.dst));
                    assert(trigger_id == actor.next_request_id);
                };
            }
            assert(packet_ready(after, packet));
        } else {
            assert(matches!(result, Ok(Outcome::Applied { sent_index: None })));
        }

        let base = if before.immediate_reply.is_some() {
            before.queue@
        } else if let Some((position, _, _)) = before.planned_work(retired) {
            before.queue@.skip(retired as int).remove(position as int)
        } else {
            before.queue@.skip(retired as int)
        };
        assert(self.after_selection(base, self.next_host, result));
        match turn {
            Turn::Start | Turn::Timeout { .. } => assert(base.len() == 0),
            Turn::Deliver { .. } => {
                if ghost_packet.msg.query_id().is_some() {
                    assert(base.len() == 1);
                    assert(base[0] == before.queue@[retired as int + 1]);
                } else if ghost_packet.msg is RectifyTrigger {
                    assert(base.len() == 0);
                } else {
                    assert(base.len() == 1 && base[0] == before.queue@[0]);
                }
            },
            Turn::Done => {},
        }
        assert(base.len() == new_retired || (outgoing matches Some(packet)
            && (packet.msg is StabilizeFromSuccessorReply || packet.msg is RectifyResponse)
            && base.len() == 1));
        // A consumed reply retires the timer for the request it answered.
        if new_retired == 1 {
            assert(self.queue@[0] == before.queue@[0]);
            let timer = match self.queue@[0] { Work::Timeout(timer) => timer, _ => arbitrary() };
            assert(!self.driver.timer_current(timer));
            assert(self.retired(0));
        }
        assert(self.initial_queue(new_retired));
        match next_turn {
            Turn::Deliver { index } => {
                let packet = self.driver.sent_packets()[index as int];
                if packet.model().msg is StabilizeFromSuccessorReply || packet.model().msg is RectifyResponse {
                    assert(index > 0);
                    assert(self.driver.sent_packets()[index as int - 1] == sent[index as int - 1]);
                    assert(self.queue@[0] == before.queue@[retired as int + 1]);
                    assert(self.timer_at(0, self.driver.sent_packets()[index as int - 1]));
                } else if packet.model().query_id().is_some() {
                    assert(self.schedule_added(base, index));
                    assert(base.len() == new_retired);
                    assert(self.queue@[new_retired as int + 1] matches Work::Timeout(timer)
                        && Self::timer_matches(timer, packet));
                    assert(self.timer_at(new_retired as int + 1, packet));
                }
            },
            _ => {},
        }
        assert(self.turn_state(next_turn, new_retired));
        assert forall |peer: HostID| #[trigger] after.is_member(peer) implies
            state.is_member(peer) && after.host_states.index(peer).next_request_id
                <= state.host_states.index(peer).next_request_id + 1 by {
            assert(state.host_states.contains_key(peer));
        };
    }

    pub(super) proof fn bootstrap_round_ready(&self)
        requires
            self.valid(), self.next_host == 0,
            forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) ==> {
                let host = self.model().host_states.index(id);
                host.id() == id && host.has_initial_request_state() && host.has_valid_positions()
            },
            self.immediate_reply.is_none(), self.queue@.len() == 0,
            self.model().host_states.dom() =~= set![
                HostID { value: 0 }, HostID { value: 1 }, HostID { value: 2 }, HostID { value: 3 },
            ],
            Self::has_bootstrap_members(self.model()),
            forall |id: HostID| #[trigger] self.model().is_member(id) ==>
                self.model().host_states.index(id).successors == clockwise(id),
        ensures
            self.round_boundary(),
            forall |rounds: nat| rounds * MAX_ROUND_STEPS <= u64::MAX ==> #[trigger] self.round_capacity(rounds),
    {
        reveal(Runner::turn_state);
        broadcast use vstd::map::group_map_lemmas;
        broadcast use vstd::set::group_set_lemmas;
        let state = self.model();
        assert((1u64 << crate::ring::M) == 0x8000_0000_0000_0000u64) by (bit_vector);
        assert forall |id: HostID| #[trigger] state.host_states.contains_key(id) == (id.value < 4)
            && (id.value < 4 ==> {
                let host = state.host_states.index(id);
                host.is_live && host.id == id && host.successors == clockwise(id)
                    && host.predecessor.well_formed()
            }) by {
            assert(state.host_states.dom().contains(id) == (id.value < 4)) by {
                if id.value < 4 {
                    let a = HostID { value: 0 };
                    let b = HostID { value: 1 };
                    let c = HostID { value: 2 };
                    let d = HostID { value: 3 };
                    assert(id == a || id == b || id == c || id == d);
                }
            };
            if id.value < 4 {
                assert(state.host_states.contains_key(id));
                assert(state.is_member(id));
                assert(state.host_states.index(id).has_valid_positions());
            }
        };
        assert forall |id: HostID| #[trigger] state.is_member(id) implies
            state.host_states.index(id).has_initial_request_state() by {
            assert(state.host_states.contains_key(id));
        };
        assert forall |id: HostID, src: HostID, number: nat|
            state.is_member(id) && state.is_member(src)
            && #[trigger] state.host_states.index(id).handled_rectify_trigger((src, number))
            implies number < state.host_states.index(src).next_request_id by {
            assert(state.host_states.index(id).handled_rectify_triggers.is_empty());
        };
    }

    /// A drained turn may have one retired timer at the head of the queue.
    pub(crate) closed spec fn round_boundary(&self) -> bool {
        self.turn_state(Turn::Start, self.queue@.len())
    }

    proof fn boundary_idle(&self)
        requires self.round_boundary(),
        ensures pending_only(self.model(), None), ring_layout(self.model()), self.valid(),
    {
        reveal(Runner::turn_state);
    }

    pub(crate) closed spec fn scheduled_host(&self) -> usize {
        self.next_host
    }

    pub(crate) open spec fn round_capacity(&self, rounds: nat) -> bool {
        forall |id: HostID| #[trigger] self.model().is_member(id) ==>
            self.model().host_states.index(id).next_request_id + rounds * MAX_ROUND_STEPS <= u64::MAX
    }

    spec fn waiting_send(&self, turn: Turn) -> Option<nat> {
        match turn {
            Turn::Deliver { index } => Some(self.driver.send_origins()[index as int]),
            _ => None,
        }
    }

    proof fn extend_service(
        &self, before: &Self, start: nat, turn: Turn, next: Turn,
        drop_at: Map<nat, nat>, new_drops: Map<nat, nat>,
    )
        requires
            self.actions().len() == before.actions().len() + 1,
            self.actions().take(before.actions().len() as int) == before.actions(),
            served(before.actions(), drop_at, start, before.waiting_send(turn)),
            self.actions().last().sent_packet().is_some() ==> self.waiting_send(next) == Some(before.actions().len()),
            before.waiting_send(turn) matches Some(origin) ==> origin + 1 == before.actions().len()
                && (self.actions().last().dispatches_send(origin)
                    || new_drops.get(before.actions().len()) == Some(origin)),
            forall |at: nat| at < before.actions().len() ==>
                #[trigger] new_drops.get(at) == drop_at.get(at),
        ensures served(self.actions(), new_drops, start, self.waiting_send(next)),
    {
        broadcast use vstd::seq::group_seq_axioms;
        let actions = self.actions();
        let previous = before.actions();
        assert forall |send: int| start <= send < actions.len()
            && #[trigger] actions[send].sent_packet().is_some() && self.waiting_send(next) != Some(send as nat)
            implies send + 1 < actions.len()
                && (actions[send + 1].dispatches_send(send as nat)
                    || new_drops.get((send + 1) as nat) == Some(send as nat)) by {
            assert(send < previous.len());
            assert(actions[send] == previous[send]);
            if before.waiting_send(turn) == Some(send as nat) {
                assert(send + 1 == previous.len());
                assert(actions[send + 1] == actions.last());
            } else {
                assert(previous[send].sent_packet().is_some());
                assert(send + 1 < previous.len());
                assert(actions[send + 1] == previous[send + 1]);
                assert(new_drops.get((send + 1) as nat) == drop_at.get((send + 1) as nat));
            }
        }
    }

    #[verifier::rlimit(30)]
    fn take_turn_step(
        &mut self, Ghost(turn): Ghost<Turn>, Ghost(retired): Ghost<nat>,
        Ghost(start): Ghost<nat>, Ghost(drops): Ghost<Map<nat, nat>>, Ghost(budget): Ghost<nat>,
    ) -> (step: (bool, Ghost<(Turn, nat, Map<nat, nat>)>))
        requires
            old(self).turn_state(turn, retired), !(turn is Done),
            budget > 0, old(self).storage_ready(budget),
            served(old(self).actions(), drops, start, old(self).waiting_send(turn)),
            valid_drops(old(self).actions(), drops, old(self).model()),
            old(self).waiting_send(turn) matches Some(origin) ==> origin + 1 == old(self).actions().len(),
        ensures
            ({
                let (next, skipped, discarded) = step.1@;
                final(self).turn_state(next, skipped)
                    && remaining(next, final(self).driver.sent_packets())
                        < remaining(turn, old(self).driver.sent_packets())
                    && (step.0 == (next is Done))
                    && (!(next is Start))
                    && (next is Done ==> final(self).round_boundary())
                    && served(final(self).actions(), discarded, start, final(self).waiting_send(next))
                    && valid_drops(final(self).actions(), discarded, final(self).model())
                    && (final(self).waiting_send(next) matches Some(origin) ==> origin + 1 == final(self).actions().len())
            }),
            final(self).actions().len() == old(self).actions().len() + 1,
            final(self).actions().take(old(self).actions().len() as int) == old(self).actions(),
            final(self).records_step(old(self)),
            final(self).storage_ready((budget - 1) as nat),
            if turn is Start {
                final(self).next_host == (old(self).next_host + 1) % 4
                    && final(self).actions().last().starts_stabilization(HostID { value: old(self).next_host as u64 })
            } else {
                final(self).next_host == old(self).next_host
            },
            forall |peer: HostID| #[trigger] final(self).model().is_member(peer) ==>
                old(self).model().is_member(peer) && final(self).model().host_states.index(peer).next_request_id
                    <= old(self).model().host_states.index(peer).next_request_id + 1,
    {
        let ghost before = *self;
        proof {
            self.select_turn(turn, retired);
        }
        let (_id, _event, result) = self.step_recorded(Ghost(retired));
        let ghost next = Self::next_turn(turn, result);
        let ghost discarded;
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert((_id, _event) == before.chosen(retired));
            assert(self.next_is_ready(&before, turn, retired, result)) by { reveal(Runner::next_is_ready); }
            self.advance_turn(&before, turn, retired, budget, result);
            let edge = before.actions().len();
            let label = self.actions()[edge as int];
            assert(label == self.actions().last());
            assert(self.records_step(&before)) by { reveal(Runner::records_step); }
            let dropped = if let Turn::Deliver { index } = turn {
                before.driver.sent_origin(index);
                let origin = before.driver.send_origins()[index as int];
                if matches!(result, Ok(Outcome::Ignored)) {
                    assert(!before.model().is_member(_id));
                    Some(origin)
                } else {
                    assert(label.dispatches_send(origin));
                    None
                }
            } else {
                None
            };
            discarded = record_drops(before.actions(), self.actions(), before.model(), drops, dropped);
            assert(valid_drops(self.actions(), discarded, self.model()));
            self.extend_service(&before, start, turn, next, drops, discarded);
            if turn is Start {
                assert(label.starts_stabilization(_id));
            }
            if next is Done {
                assert(self.round_boundary()) by { reveal(Runner::turn_state); }
            }
        }
        (matches!(result, Ok(Outcome::Applied { sent_index: None })), Ghost((next, before.retired_after(turn), discarded)))
    }

    #[verifier::rlimit(60)]
    fn run_turn(
        &mut self, Ghost(start): Ghost<nat>, Ghost(drops): Ghost<Map<nat, nat>>,
        Ghost(prefix): Ghost<FiniteExecution>,
    ) -> (updated: Ghost<(Map<nat, nat>, FiniteExecution)>)
        requires
            old(self).round_boundary(), old(self).storage_ready(MAX_TURN_STEPS as nat),
            start <= old(self).actions().len(), served(old(self).actions(), drops, start, None),
            valid_drops(old(self).actions(), drops, old(self).model()),
            prefix.extends_trace(prefix, old(self).actions(), old(self).model()),
        ensures
            final(self).round_boundary(),
            final(self).next_host == (old(self).next_host + 1) % 4,
            old(self).actions().len() < final(self).actions().len() <= old(self).actions().len() + MAX_TURN_STEPS,
            final(self).actions().take(old(self).actions().len() as int) == old(self).actions(),
            final(self).actions()[old(self).actions().len() as int].starts_stabilization(HostID {
                value: old(self).next_host as u64,
            }),
            served(final(self).actions(), updated@.0, start, None),
            valid_drops(final(self).actions(), updated@.0, final(self).model()),
            updated@.1.extends_trace(prefix, final(self).actions(), final(self).model()),
            forall |id: HostID| #[trigger] final(self).model().is_member(id) ==>
                final(self).model().host_states.index(id).next_request_id
                    <= old(self).model().host_states.index(id).next_request_id + MAX_TURN_STEPS,
    {
        proof { self.boundary_idle(); }
        let ghost mut turn = Turn::Start;
        let ghost mut retired = self.queue@.len();
        let ghost mut discarded = drops;
        let ghost initial = self.actions().len();
        let ghost mut budget = MAX_TURN_STEPS as nat;
        let ghost mut trace = prefix;
        loop
            invariant
                self.turn_state(turn, retired), !(turn is Done),
                self.storage_ready(budget),
                remaining(turn, self.driver.sent_packets()) <= budget,
                initial <= self.actions().len(),
                self.actions().len() + budget == initial + MAX_TURN_STEPS,
                self.actions().take(initial as int) == old(self).actions(),
                trace.extends_trace(prefix, self.actions(), self.model()),
                (turn is Start) == (self.actions().len() == initial),
                if turn is Start { self.next_host == old(self).next_host } else {
                    self.next_host == (old(self).next_host + 1) % 4
                        && self.actions()[initial as int].starts_stabilization(HostID { value: old(self).next_host as u64 })
                },
                served(self.actions(), discarded, start, self.waiting_send(turn)),
                valid_drops(self.actions(), discarded, self.model()),
                self.waiting_send(turn) matches Some(origin) ==> origin + 1 == self.actions().len(),
                forall |id: HostID| #[trigger] self.model().is_member(id) ==>
                    self.model().host_states.index(id).next_request_id + budget
                        <= old(self).model().host_states.index(id).next_request_id + MAX_TURN_STEPS,
            decreases budget,
        {
            let ghost before = *self;
            assert(remaining(turn, before.driver.sent_packets()) > 0) by {
                reveal(Runner::turn_state);
            };
            let (done, progress) = self.take_turn_step(
                Ghost(turn), Ghost(retired), Ghost(start), Ghost(discarded), Ghost(budget),
            );
            proof {
                broadcast use vstd::seq::group_seq_axioms;
                assert(self.actions().take(initial as int) =~= before.actions().take(initial as int));
                trace = self.extend_turn_trace(&before, trace, prefix);
                assert forall |peer: HostID| #[trigger] self.model().is_member(peer) implies
                    self.model().host_states.index(peer).next_request_id + budget - 1
                        <= old(self).model().host_states.index(peer).next_request_id + MAX_TURN_STEPS by {
                    assert(before.model().is_member(peer));
                };
                let (next, skipped, updated) = progress@;
                retired = skipped;
                discarded = updated;
                turn = next;
                budget = (budget - 1) as nat;
            }
            if done {
                return Ghost((discarded, trace));
            }
        }
    }

    /// Steps the normal scheduler until each fixed member has completed one turn.
    #[verifier::rlimit(60)]
    fn run_round(&mut self, Ghost(prefix): Ghost<FiniteExecution>)
        -> (completed: Ghost<(Map<nat, nat>, FiniteExecution)>)
        requires
            old(self).round_boundary(), old(self).round_capacity(1),
            prefix.is_valid(), prefix.membership_is_stable(),
            prefix.actions == old(self).actions(), prefix.states.last() == old(self).model(),
        ensures
            final(self).round_boundary(),
            final(self).scheduled_host() == old(self).scheduled_host(),
            old(self).actions().len() < final(self).actions().len() <= old(self).actions().len() + MAX_ROUND_STEPS,
            final(self).actions().take(old(self).actions().len() as int) == old(self).actions(),
            served(final(self).actions(), completed@.0, old(self).actions().len(), None),
            valid_drops(final(self).actions(), completed@.0, final(self).model()),
            completed@.1.is_valid(), completed@.1.membership_is_stable(),
            completed@.1.actions == final(self).actions(), completed@.1.states.last() == final(self).model(),
            completed@.1.states.take(prefix.states.len() as int) == prefix.states,
            final(self).model().same_membership(old(self).model()),
            forall |id: HostID| #[trigger] final(self).model().is_member(id) ==>
                final(self).model().host_states.index(id).pending_request.is_none()
                    && final(self).model().host_states.index(id).next_request_id
                        <= old(self).model().host_states.index(id).next_request_id + MAX_ROUND_STEPS,
            forall |id: HostID| #[trigger] old(self).model().is_member(id) ==>
                exists |edge: int| old(self).actions().len() <= edge < final(self).actions().len()
                    && #[trigger] final(self).actions()[edge].starts_stabilization(id),
    {
        let ghost start = self.actions().len();
        let ghost mut drops = Map::<nat, nat>::empty();
        let ghost mut starts = Seq::<nat>::empty();
        let ghost mut trace = prefix;
        assert(trace.extends_trace(prefix, self.actions(), self.model())) by {
            reveal(FiniteExecution::extends_trace);
            broadcast use vstd::seq::group_seq_axioms;
            assert(trace.states.take(trace.states.len() as int) =~= trace.states);
        };
        proof {
            self.boundary_idle();
            vstd::arithmetic::div_mod::lemma_small_mod(self.next_host as nat, 4);
        }
        let mut turns = 0usize;
        while turns < BOOTSTRAP_SIZE
            invariant
                turns <= 4, BOOTSTRAP_SIZE == 4,
                start == old(self).actions().len(),
                self.round_boundary(),
                self.storage_ready(((4 - turns) * MAX_TURN_STEPS) as nat),
                forall |id: HostID| #[trigger] self.model().is_member(id) ==>
                    old(self).model().is_member(id) && self.model().host_states.index(id).next_request_id
                        <= old(self).model().host_states.index(id).next_request_id + turns * MAX_TURN_STEPS,
                self.next_host == (old(self).next_host + turns) % 4,
                start + turns <= self.actions().len() <= start + turns * MAX_TURN_STEPS,
                self.actions().take(start as int) == old(self).actions(),
                trace.extends_trace(prefix, self.actions(), self.model()),
                served(self.actions(), drops, start, None),
                valid_drops(self.actions(), drops, self.model()),
                starts.len() == turns,
                forall |i: int| 0 <= i < turns ==> {
                    let edge = #[trigger] starts[i];
                    start <= edge < self.actions().len()
                        && self.actions()[edge as int].starts_stabilization(HostID {
                            value: ((old(self).next_host + i) % 4) as u64,
                        })
                },
            decreases BOOTSTRAP_SIZE - turns,
        {
            assert(self.storage_ready(MAX_TURN_STEPS as nat));
            proof { self.boundary_idle(); }
            let ghost before = *self;
            assert(trace.extends_trace(trace, self.actions(), self.model())) by {
                reveal(FiniteExecution::extends_trace);
                broadcast use vstd::seq::group_seq_axioms;
                assert(trace.states.take(trace.states.len() as int) =~= trace.states);
            };
            let Ghost(result) = self.run_turn(Ghost(start), Ghost(drops), Ghost(trace));
            let ghost (updated, extended) = result;
            proof {
                self.boundary_idle();
                broadcast use vstd::seq::group_seq_axioms;
                assert(self.actions().take(start as int) =~= before.actions().take(start as int));
                vstd::arithmetic::div_mod::lemma_add_mod_noop((old(self).next_host + turns) as int, 1, 4);
                assert forall |id: HostID| #[trigger] self.model().is_member(id) implies
                    self.model().host_states.index(id).next_request_id + (3 - turns) * MAX_TURN_STEPS <= u64::MAX
                        && old(self).model().is_member(id) && self.model().host_states.index(id).next_request_id
                            <= old(self).model().host_states.index(id).next_request_id + (turns + 1) * MAX_TURN_STEPS by {
                    assert(before.model().host_states.contains_key(id) == (id.value < 4));
                    assert(self.model().host_states.contains_key(id) == (id.value < 4));
                    assert(before.model().is_member(id));
                };
                let earlier_starts = starts;
                starts = starts.push(before.actions().len());
                assert forall |i: int| 0 <= i < turns + 1 implies ({
                    let edge = #[trigger] starts[i];
                    start <= edge < self.actions().len()
                        && self.actions()[edge as int].starts_stabilization(HostID {
                            value: ((old(self).next_host + i) % 4) as u64,
                        })
                }) by {
                    if i < turns {
                        let edge = earlier_starts[i];
                        assert(self.actions()[edge as int] == before.actions()[edge as int]);
                    }
                };
                drops = updated;
                extended.extends_trace_transitively(
                    trace, prefix, self.actions(), self.model(), before.actions(), before.model(),
                );
                trace = extended;
            }
            turns += 1;
        }
        proof {
            reveal(FiniteExecution::extends_trace);
            self.boundary_idle();
            old(self).boundary_idle();
            assert forall |id: HostID| #[trigger] self.model().is_member(id) == old(self).model().is_member(id) by {
                assert(self.model().host_states.contains_key(id) == (id.value < 4));
                assert(old(self).model().host_states.contains_key(id) == (id.value < 4));
            };
            use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
            lemma_fundamental_div_mod_converse(old(self).next_host + 4, 4, 1, old(self).next_host as int);
            assert forall |id: HostID| #[trigger] old(self).model().is_member(id) implies
                exists |edge: int| start <= edge < self.actions().len()
                    && #[trigger] self.actions()[edge].starts_stabilization(id) by {
                assert(old(self).model().host_states.contains_key(id));
                assert(id.value < 4);
                let i = if id.value >= old(self).next_host { id.value - old(self).next_host }
                    else { id.value + 4 - old(self).next_host };
                assert(0 <= i < 4);
                lemma_fundamental_div_mod_converse(
                    old(self).next_host + i, 4, if id.value >= old(self).next_host { 0 } else { 1 },
                    id.value as int,
                );
                let edge = starts[i] as int;
                assert(self.actions()[edge].starts_stabilization(id));
            };
        }
        Ghost((drops, trace))
    }

    /// Drives successive rounds from bootstrap using the normal scheduler.
    pub(crate) fn run_rounds(&mut self, rounds: usize) -> (completed: Ghost<CompletedRounds>)
        requires
            old(self).round_boundary(), old(self).round_capacity(rounds as nat),
            old(self).model().init(), old(self).actions().len() == 0,
        ensures
            completed@.certifies(rounds as nat),
            completed@.trace.states[0] == old(self).model(),
            completed@.trace.states.last() == final(self).model(),
            completed@.trace.actions == final(self).actions(),
            final(self).round_boundary(),
            rounds <= final(self).actions().len() <= rounds * MAX_ROUND_STEPS,
    {
        let ghost mut completed = CompletedRounds {
            trace: FiniteExecution { states: seq![self.model()], actions: self.actions() },
            boundaries: seq![0nat],
        };
        let mut round = 0usize;
        while round < rounds
            invariant
                round <= rounds,
                self.round_boundary(), self.round_capacity((rounds - round) as nat),
                completed.certifies(round as nat),
                completed.trace.states[0] == old(self).model(),
                completed.trace.states.last() == self.model(),
                completed.trace.actions == self.actions(),
                round <= self.actions().len() <= round * MAX_ROUND_STEPS,
            decreases rounds - round,
        {
            let ghost before = *self;
            assert(MAX_ROUND_STEPS == 36);
            assert(self.round_capacity(1)) by {
                assert forall |id: HostID| #[trigger] self.model().is_member(id) implies
                    self.model().host_states.index(id).next_request_id + MAX_ROUND_STEPS <= u64::MAX by {
                    assert(self.model().host_states.index(id).next_request_id
                        + (rounds - round) * MAX_ROUND_STEPS <= u64::MAX);
                };
            };
            let Ghost(result) = self.run_round(Ghost(completed.trace));
            let ghost (drops, trace) = result;
            proof {
                broadcast use vstd::seq::group_seq_axioms;
                let start = before.actions().len();
                assert(0 < completed.trace.states.len() <= trace.states.len());
                assert(trace.states[0] == completed.trace.states[0]);
                assert(trace.states.last() == trace.states[trace.states.len() - 1]);
                assert(self.model().same_membership(trace.states[0]));
                assert(before.model().same_membership(trace.states[0]));
                assert forall |edge: int| start <= edge < trace.actions.len()
                    && #[trigger] trace.actions[edge].sent_packet().is_some()
                    && trace.states[0].is_member(trace.actions[edge].sent_packet().unwrap().dst) implies
                        edge + 1 < trace.actions.len() && trace.actions[edge + 1].dispatches_send(edge as nat) by {
                    let packet = trace.actions[edge].sent_packet().unwrap();
                    assert(self.model().is_member(packet.dst));
                    if drops.get((edge + 1) as nat) == Some(edge as nat) {
                        assert(drops.contains_key((edge + 1) as nat));
                        assert(drops.index((edge + 1) as nat) == edge);
                    }
                };
                assert forall |id: HostID| #[trigger] trace.states[0].is_member(id) implies
                    exists |edge: int| start <= edge < trace.actions.len()
                        && #[trigger] trace.actions[edge].starts_stabilization(id) by {
                    assert(before.model().is_member(id));
                };
                assert forall |id: HostID| #[trigger] self.model().is_member(id) implies
                    self.model().host_states.index(id).next_request_id
                        + (rounds - round - 1) * MAX_ROUND_STEPS <= u64::MAX by {
                    assert(before.model().is_member(id));
                    assert(before.model().host_states.index(id).next_request_id
                        + (rounds - round) * MAX_ROUND_STEPS <= u64::MAX);
                };
                assert(self.actions().len() <= (round + 1) * MAX_ROUND_STEPS);
                completed = completed.append_round(trace, round as nat);
            }
            round += 1;
        }
        Ghost(completed)
    }

}

} // verus!

#[cfg(test)]
mod tests {
    use super::Runner;
    use crate::ring::HostID;

    #[test]
    fn rounds_finish_with_absent_and_self_predecessors() {
        // An absent predecessor of 0 lies on the wraparound arc from 3 to 0.
        // Check both its stabilization timeout and rectification's predecessor timeout.
        for predecessors in [[7, 1, 9, 3], [0, 1, 2, 3], [7, 10, 11, 12]] {
            let mut runner = Runner::with_predecessors(predecessors.map(HostID::new));
            runner.run_rounds(2);
            assert_eq!(runner.next_host, 0);
            assert!(runner.immediate_reply.is_none());
            for id in 0..4 {
                assert!(runner.driver.host(HostID::new(id)).unwrap().pending_request.is_none());
            }
        }
    }
}
