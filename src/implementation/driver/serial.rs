//! Serial maintenance for rings with changing membership.

use super::{Driver, Event, Outcome, RequestTimer};
use crate::{hosts::R, ring::HostID};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::{hosts::{Message, Packet}, system::{SpecState, SystemAction}};

verus! {

pub(crate) const TURN_BUDGET: usize = 10 + 2 * (R - 1);

spec fn pending_only(state: SpecState, pending: Option<(HostID, HostID, Message)>) -> bool {
    forall |id: HostID| #[trigger] state.is_member(id) ==> state.host_states.index(id).pending_request
        == match pending {
            Some((owner, peer, msg)) if id == owner => Some((peer, msg)),
            _ => None,
        }
}

spec fn expected_pending(packet: Packet) -> Option<(HostID, HostID, Message)> {
    match packet.msg {
        Message::StabilizeFromSuccessorReq { .. } | Message::StabilizeFromPredecessorReq { .. }
            | Message::RectifyRequest { .. } => Some((packet.src, packet.dst, packet.msg)),
        Message::StabilizeFromSuccessorReply { request_id, .. } =>
            Some((packet.dst, packet.src, Message::StabilizeFromSuccessorReq { request_id })),
        Message::StabilizeFromPredecessorReply { request_id, .. } =>
            Some((packet.dst, packet.src, Message::StabilizeFromPredecessorReq { request_id })),
        Message::RectifyResponse { request_id, candidate } =>
            Some((packet.dst, packet.src, Message::RectifyRequest { request_id, candidate })),
        _ => None,
    }
}

spec fn remaining(packet: Packet, first_live: int) -> nat {
    match packet.msg {
        Message::StabilizeFromSuccessorReq { .. } => (9 + 2 * first_live) as nat,
        Message::StabilizeFromSuccessorReply { .. } => 8,
        Message::StabilizeFromPredecessorReq { .. } => 7,
        Message::StabilizeFromPredecessorReply { .. } => 6,
        Message::RectifyTrigger { .. } => 5,
        Message::RectifyRequest { .. } => 3,
        Message::RectifyResponse { .. } => 1,
        _ => 0,
    }
}

// Reply packets originated on the preceding edge and have its current snapshot.
spec fn packet_ready(state: SpecState, packet: Packet, first_live: int) -> bool {
    let src = state.host_states.index(packet.src);
    let dst = state.host_states.index(packet.dst);
    state.is_member(packet.src) && pending_only(state, expected_pending(packet))
        && match packet.msg {
            Message::StabilizeFromSuccessorReq { .. } =>
                src.successors().len() == R && packet.dst == src.successors()[0]
                    && 0 <= first_live < R && state.is_member(src.successors()[first_live]),
            Message::StabilizeFromSuccessorReply { succ_list, .. } =>
                state.is_member(packet.dst) && dst.successors().len() == R
                    && packet.src == dst.successors()[0] && succ_list.len() == R,
            Message::StabilizeFromPredecessorReq { .. } =>
                src.successors().len() == R && state.is_member(src.successors()[0]),
            Message::StabilizeFromPredecessorReply { succ_list, .. } =>
                state.is_member(packet.dst) && succ_list.len() == R,
            Message::RectifyTrigger { .. } => state.is_member(packet.dst),
            Message::RectifyRequest { .. } => packet.dst == src.predecessor(),
            Message::RectifyResponse { .. } => state.is_member(packet.dst) && packet.src == dst.predecessor(),
            _ => false,
        }
}

pub(in crate::implementation) open spec fn live_sends_served(
    actions: Seq<SystemAction>, state: SpecState, start: nat, end: nat,
) -> bool {
    forall |edge: int| start <= edge < end
        && (#[trigger] actions[edge].sent_packet() matches Some(packet) && state.is_member(packet.dst))
        ==> edge + 1 < actions.len() && actions[edge + 1].dispatches_send(edge as nat)
}

impl Driver {
    pub(in crate::implementation) fn is_member_exec(&self, id: HostID) -> (live: bool)
        ensures live == self.model().is_member(id),
    {
        super::is_live_host(&self.hosts, id)
    }

    pub(in crate::implementation) proof fn initially_idle(&self)
        requires self.model().init(),
        ensures self.idle(),
    {
        self.model().initial_members_are_idle();
    }

    pub(in crate::implementation) proof fn membership_keeps_idle(&self, before: &Self, label: SystemAction, applied: bool)
        requires before.idle(), self.records_membership_change(before, label, applied),
            label is Register || (label matches SystemAction::Host { action, .. } && (action is Join || action is Fail)),
        ensures self.idle(),
    {
        if applied {
            self.model().membership_members_are_idle(before.model(), label);
        }
    }

    pub(in crate::implementation) open spec fn idle(&self) -> bool {
        self.model().members_idle()
    }

    pub(in crate::implementation) open spec fn counter_capacity(&self, budget: nat) -> bool {
        forall |id: HostID| #[trigger] self.model().is_member(id) ==>
            self.model().host_states.index(id).next_request_id + budget <= u64::MAX
    }

    /// Reserve enough counter headroom to finish the round before starting it.
    pub(in crate::implementation) fn can_complete_round(&self, keys: &Vec<u64>) -> (ready: bool)
        requires
            self.model().maintenance_safe(), keys@.len() == self.registered_count(),
            forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) == keys@.contains(id.value),
        ensures ready == self.counter_capacity((self.registered_count() * TURN_BUDGET) as nat),
    {
        let count = keys.len() as u64;
        let budget = match count.checked_mul(TURN_BUDGET as u64) {
            Some(budget) => budget,
            None => {
                proof {
                    let member = self.model().maintenance_has_member();
                    assert(self.model().is_member(member));
                    assert(self.model().host_states.index(member).next_request_id
                        + self.registered_count() * TURN_BUDGET > u64::MAX);
                }
                return false;
            },
        };
        let mut i = 0;
        while i < keys.len()
            invariant
                i <= keys@.len(), budget == self.registered_count() * TURN_BUDGET,
                self.model().maintenance_safe(),
                forall |j: int| 0 <= j < i ==> ({
                    let id = HostID { value: #[trigger] keys@[j] };
                    self.model().is_member(id) ==> self.model().host_states.index(id).next_request_id + budget <= u64::MAX
                }),
            decreases keys@.len() - i,
        {
            let key = keys[i];
            let id = HostID::new(key);
            if id.value == key {
                if let Some(host) = self.host(id) {
                    if host.is_live && host.next_request_id > u64::MAX - budget {
                        assert(self.model().is_member(id));
                        return false;
                    }
                }
            } else {
                proof {
                    let raw = HostID { value: key };
                    if self.model().is_member(raw) {
                        self.model().maintenance_member(raw);
                        HostID::from_in_range(raw.value);
                        assert(false);
                    }
                }
            }
            i += 1;
        }
        assert forall |id: HostID| #[trigger] self.model().is_member(id) implies
            self.model().host_states.index(id).next_request_id + budget <= u64::MAX by {
            assert(self.model().host_states.contains_key(id));
            let j = keys@.lemma_contains_to_index(id.value);
            assert(keys@[j] == id.value);
        };
        true
    }

    #[verifier::opaque]
    spec fn serial_ready(&self, index: usize, first_live: int) -> bool {
        let packet = self.sent_packets()[index as int].model();
        index + 1 == self.sent_packets().len()
            && self.send_origins()[index as int] + 1 == self.actions().len()
            && self.delivery_has_current_reply(Event::Deliver { sent_index: index })
            && packet_ready(self.model(), packet, first_live)
    }

    /// Check the common effects of a maintenance edge, including its counter budget.
    proof fn serial_edge(
        &self, before: &Self, id: HostID, event: Event, result: Result<Outcome, super::CounterExhausted>,
        budget: nat,
    )
        requires
            before.model().maintenance_safe(), before.delivery_has_current_reply(event),
            before.counter_capacity(budget), budget > 0,
            self.model().next_non_join_with_current_replies(before.model()),
            self.model().same_membership(before.model()),
            self.completes(before, id, event, result),
            !matches!(result, Ok(Outcome::Applied { .. })) ==> self.model() == before.model(),
        ensures
            self.model().maintenance_safe(), self.counter_capacity((budget - 1) as nat),
            self.model().host_states.dom() == before.model().host_states.dom(),
            result is Ok,
            forall |member: HostID| #[trigger] self.model().is_member(member) ==>
                self.model().host_states.index(member).next_request_id
                    <= before.model().host_states.index(member).next_request_id + 1,
            before.transition(id, event) matches Some((next, packet)) ==>
                self.model().host_states == before.model().host_states.insert(id, next)
                && match result {
                    Ok(Outcome::Applied { sent_index: Some(index) }) =>
                        packet == Some(self.sent_packets()[index as int].model()),
                    Ok(Outcome::Applied { sent_index: None }) => packet.is_none(),
                    _ => false,
                },
    {
        broadcast use vstd::map::group_map_lemmas;
        self.model().maintenance_preserves_safety(before.model());
        if let Some((next, _)) = before.transition(id, event) {
            let host = before.model().host_states.index(id);
            assert(before.model().is_member(id));
            match event {
                Event::Deliver { sent_index } => {
                    let packet = before.sent_packets()[sent_index as int].model();
                    match packet.msg {
                        Message::StabilizeFromSuccessorReply { .. } => {},
                        Message::StabilizeFromPredecessorReply { .. } => {},
                        Message::RectifyTrigger { .. } => {},
                        _ => {},
                    }
                },
                _ => {},
            }
            assert(next.next_request_id <= host.next_request_id + 1);
            assert(before.model().host_states.index(id).next_request_id + budget <= u64::MAX);
        }
        assert forall |member: HostID| #[trigger] self.model().is_member(member) implies
            self.model().host_states.index(member).next_request_id
                <= before.model().host_states.index(member).next_request_id + 1
            && self.model().host_states.index(member).next_request_id + (budget - 1) <= u64::MAX by {
            assert(before.model().is_member(member));
        };
    }

    /// The live packet or the timeout for a dead peer is the next productive edge.
    /// The first-live index decreases when retrying a successor query.
    proof fn serial_advance(
        &self, before: &Self, packet: Packet, first_live: int, id: HostID, event: Event,
        output: Option<Packet>,
    ) -> (new_first_live: int)
        requires
            before.model().maintenance_safe(), self.model().maintenance_safe(),
            self.model().same_membership(before.model()),
            packet_ready(before.model(), packet, first_live),
            ({
                if before.model().is_member(packet.dst) {
                    event matches Event::Deliver { sent_index }
                        && before.sent_packets()[sent_index as int].model() == packet
                        && sent_index < before.sent_packets().len() && id == packet.dst
                } else {
                    event matches Event::Timeout { request_id }
                        && packet.query_id() == Some(request_id as nat) && id == packet.src
                }
            }),
            match before.transition(id, event) {
                Some((next, sent)) =>
                    self.model().host_states == before.model().host_states.insert(id, next) && output == sent,
                None => output.is_none() && self.model() == before.model(),
            },
        ensures
            output matches Some(next) ==> packet_ready(self.model(), next, new_first_live)
                && remaining(next, new_first_live) + (if before.model().is_member(packet.dst) { 1nat } else { 2nat })
                    <= remaining(packet, first_live),
            output.is_none() ==> self.idle(),
    {
        broadcast use vstd::map::group_map_lemmas;
        broadcast use vstd::seq::group_seq_axioms;
        let state = before.model();
        let after = self.model();
        let live = state.is_member(packet.dst);
        state.maintenance_member(packet.src);
        if live {
            state.maintenance_member(packet.dst);
        }
        let new_first_live = if !live && packet.msg is StabilizeFromSuccessorReq { first_live - 1 } else { 0 };
        let host = state.host_states.index(id);
        let next = after.host_states.index(id);
        assert(state.is_member(id));
        assert forall |member: HostID| #[trigger] after.is_member(member) implies
            after.host_states.index(member).pending_request == match output {
                Some(sent) => match expected_pending(sent) {
                    Some((owner, peer, msg)) if owner == member => Some((peer, msg)),
                    _ => None,
                },
                None => None,
            } by {
            assert(state.is_member(member));
            if member != id {
                assert(state.host_states.index(member).pending_request == match expected_pending(packet) {
                    Some((owner, peer, msg)) if owner == member => Some((peer, msg)),
                    _ => None,
                });
            }
            match packet.msg {
                Message::StabilizeFromSuccessorReq { .. } => {
                    if !live {
                        assert(first_live > 0);
                    }
                },
                Message::StabilizeFromSuccessorReply { .. } => {},
                Message::StabilizeFromPredecessorReq { .. } => {},
                Message::StabilizeFromPredecessorReply { .. } => {},
                Message::RectifyTrigger { .. } => {},
                Message::RectifyRequest { .. } => {},
                Message::RectifyResponse { .. } => {},
                _ => {},
            }
        };
        match packet.msg {
            Message::StabilizeFromSuccessorReq { .. } => {
                if !live {
                    assert(first_live > 0);
                    assert(next.successors()[new_first_live] == host.successors()[first_live]);
                }
            },
            Message::StabilizeFromSuccessorReply { .. } => {},
            Message::StabilizeFromPredecessorReq { .. } => {},
            Message::StabilizeFromPredecessorReply { .. } => {},
            Message::RectifyTrigger { .. } => {},
            Message::RectifyRequest { .. } => {},
            Message::RectifyResponse { .. } => {},
            _ => {},
        }
        new_first_live
    }

    /// Process one packet, trying delivery before firing the timer for a dead peer.
    /// This takes either one edge (live recipient) or two (absent recipient and timeout).
    fn serial_packet(
        &mut self, index: usize, Ghost(first_live): Ghost<int>, Ghost(budget): Ghost<nat>,
    ) -> (progress: (Option<usize>, Ghost<(int, nat)>))
        requires
            old(self).valid_provenance(), old(self).model().maintenance_safe(),
            index < old(self).sent_packets().len(),
            old(self).serial_ready(index, first_live), old(self).counter_capacity(budget),
            old(self).execution().states.last() == old(self).model(),
            old(self).execution().states.len() == old(self).actions().len() + 1,
            0 < remaining(old(self).sent_packets()[index as int].model(), first_live) <= budget,
        ensures
            final(self).valid_provenance(), final(self).model().maintenance_safe(),
            final(self).model().same_membership(old(self).model()),
            final(self).model().host_states.dom() == old(self).model().host_states.dom(),
            final(self).extends_execution(old(self)),
            ({
                let (rank, used) = progress.1@;
                1 <= used <= 2 && used <= budget
                    && final(self).actions().len() == old(self).actions().len() + used
                    && final(self).counter_capacity((budget - used) as nat)
                    && final(self).actions().take(old(self).actions().len() as int) == old(self).actions()
                    && match progress.0 {
                        Some(next_index) => final(self).serial_ready(next_index, rank)
                            && 0 < remaining(final(self).sent_packets()[next_index as int].model(), rank)
                            && remaining(final(self).sent_packets()[next_index as int].model(), rank) + used
                                <= remaining(old(self).sent_packets()[index as int].model(), first_live),
                        None => final(self).idle(),
                    }
            }),
            ({
                let edge = old(self).actions().len();
                let origin = old(self).send_origins()[index as int];
                old(self).model().is_member(old(self).sent_packets()[index as int].dst)
                    ==> final(self).actions()[edge as int].dispatches_send(origin)
            }),
            forall |peer: HostID| #[trigger] final(self).model().is_member(peer) ==>
                final(self).model().host_states.index(peer).next_request_id
                    <= old(self).model().host_states.index(peer).next_request_id + progress.1@.1,
            final(self).actions().last().sent_packet().is_some() == progress.0.is_some(),
            progress.1@.1 == 2 ==> final(self).actions()[old(self).actions().len() as int] == SystemAction::Stutter,
            forall |edge: int| old(self).actions().len() <= edge < final(self).actions().len()
                ==> match #[trigger] final(self).actions()[edge].received_origin() {
                    Some(origin) => origin + 1 == edge,
                    None => true,
                },
            forall |t: int| old(self).actions().len() < t < final(self).execution().states.len() ==>
                #[trigger] final(self).execution().states[t].same_membership(final(self).model()),
    {
        proof { reveal(Driver::serial_ready); }
        let ghost before = *self;
        let packet = self.sent_packet(index);
        let live = super::is_live_host(&self.hosts, packet.dst);
        let delivery = Event::Deliver { sent_index: index };
        let delivered = self.step(packet.dst, delivery);
        proof { self.serial_edge(&before, packet.dst, delivery, delivered, budget); }
        let ghost transition_before = *self;
        let result;
        let ghost id;
        let ghost event;
        let ghost used;
        if live {
            result = delivered;
            proof {
                id = packet.dst;
                event = delivery;
                used = 1nat;
            }
        } else {
            let timer = match RequestTimer::for_packet(packet) {
                Some(timer) => timer,
                None => { assert(false); return (None, Ghost((0int, 0nat))); },
            };
            let timeout = Event::Timeout { request_id: timer.request_id };
            proof {
                assert(transition_before.model() == before.model());
                assert(budget >= 2);
                assert(transition_before.counter_capacity((budget - 1) as nat));
            }
            result = self.step(timer.host, timeout);
            proof {
                id = timer.host;
                event = timeout;
                self.serial_edge(&transition_before, id, event, result, (budget - 1) as nat);
                used = 2nat;
            }
        }
        let sent = match result {
            Ok(Outcome::Applied { sent_index }) => sent_index,
            _ => None,
        };
        let ghost rank;
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            let prior = if live { before } else { transition_before };
            let old_packet = packet.model();
            assert(self.model().same_membership(prior.model()));
            assert(prior.model().same_membership(before.model()));
            self.model().chain_same_membership(prior.model(), before.model());
            let output = match sent {
                Some(i) => Some(self.sent_packets()[i as int].model()),
                None => None,
            };
            if live {
                if before.transition(id, event).is_none() {
                    let state = before.model();
                    state.maintenance_member(id);
                    match old_packet.msg {
                        Message::RectifyTrigger { trigger_id } => {
                            assert(state.host_states.index(id).handled_rectify_trigger((old_packet.src, trigger_id)));
                        },
                        _ => assert(false),
                    }
                    assert(before.duplicate_notification(id, event));
                }
                assert(self.actions().last().dispatches_send(before.send_origins()[index as int]));
            } else {
                assert(self.actions().last() == SystemAction::Stutter
                    || self.actions().last() matches SystemAction::Host { received_from: None, .. });
            }
            rank = self.serial_advance(&prior, old_packet, first_live, id, event, output);
            if let Some(new_index) = sent {
                assert(self.send_origins()[new_index as int] + 1 == self.actions().len());
                assert(self.serial_ready(new_index, rank));
                assert(prior.model().is_member(packet.dst) == live);
                assert(used == if live { 1nat } else { 2nat });
                assert(remaining(self.sent_packets()[new_index as int].model(), rank) + used
                    <= remaining(before.sent_packets()[index as int].model(), first_live));
            } else {
                assert(self.idle());
            }
            self.chain_execution(prior, before);
            assert(self.actions().take(before.actions().len() as int) =~= before.actions());
            assert(1 <= used <= 2 && used <= budget);
            assert(self.actions().len() == before.actions().len() + used);
            assert forall |edge: int| before.actions().len() <= edge < self.actions().len()
                implies match #[trigger] self.actions()[edge].received_origin() {
                    Some(origin) => origin + 1 == edge,
                    None => true,
                } by {
                if live {
                    assert(edge == self.actions().len() - 1);
                    assert(self.actions()[edge].dispatches_send(before.send_origins()[index as int]));
                } else if edge == before.actions().len() {
                    assert(self.actions()[edge] == transition_before.actions().last());
                } else {
                    assert(self.actions()[edge] == self.actions().last());
                }
            };
            assert(self.counter_capacity((budget - used) as nat));
            assert forall |t: int| before.actions().len() < t < self.execution().states.len()
                implies #[trigger] self.execution().states[t].same_membership(self.model()) by {
                if !live && t == before.actions().len() + 1 {
                    assert(self.execution().states[t] == transition_before.execution().states[t]);
                    assert(transition_before.execution().states[t] == before.model());
                } else {
                    assert(t == self.actions().len());
                    assert(self.execution().states[t] == self.model());
                }
            };
            assert forall |peer: HostID| #[trigger] self.model().is_member(peer) implies
                self.model().host_states.index(peer).next_request_id
                    <= before.model().host_states.index(peer).next_request_id + used by {
                assert(prior.model().is_member(peer));
            };
        }
        (sent, Ghost((rank, used)))
    }

    /// One round-robin turn starts with an idle driver and drains its whole exchange.
    pub(in crate::implementation) fn serial_turn(&mut self, id: HostID)
        requires
            old(self).valid_provenance(), old(self).model().maintenance_safe(), old(self).idle(),
            old(self).model().is_member(id), old(self).counter_capacity(TURN_BUDGET as nat),
            old(self).execution().states.last() == old(self).model(),
            old(self).execution().states.len() == old(self).actions().len() + 1,
        ensures
            final(self).valid_provenance(), final(self).model().maintenance_safe(), final(self).idle(),
            final(self).model().same_membership(old(self).model()),
            final(self).model().host_states.dom() == old(self).model().host_states.dom(),
            final(self).extends_execution(old(self)),
            final(self).actions().take(old(self).actions().len() as int) == old(self).actions(),
            old(self).actions().len() < final(self).actions().len() <= old(self).actions().len() + TURN_BUDGET,
            final(self).actions()[old(self).actions().len() as int].starts_stabilization(id),
            live_sends_served(final(self).actions(), final(self).model(),
                old(self).actions().len(), final(self).actions().len()),
            final(self).execution().serves_live_sends(old(self).actions().len(), final(self).actions().len()),
            final(self).execution().serial_dispatches(old(self).actions().len(), final(self).actions().len()),
            forall |t: int| old(self).actions().len() <= t < final(self).execution().states.len() ==>
                #[trigger] final(self).execution().states[t].same_membership(old(self).model()),
            forall |peer: HostID| #[trigger] final(self).model().is_member(peer) ==>
                final(self).model().host_states.index(peer).next_request_id
                    <= old(self).model().host_states.index(peer).next_request_id + TURN_BUDGET,
    {
        proof { self.model().maintenance_member(id); }
        let ghost before = *self;
        let ghost mut budget = (TURN_BUDGET - 1) as nat;
        let event = Event::Stabilize;
        let started = self.step(id, event);
        proof { self.serial_edge(&before, id, event, started, TURN_BUDGET as nat); }
        let mut index = match started {
            Ok(Outcome::Applied { sent_index: Some(index) }) => index,
            _ => { assert(false); return; },
        };
        let ghost first = choose |i: int| 0 <= i < R
            && #[trigger] before.model().is_member(before.model().host_states.index(id).successors()[i]);
        let ghost mut first_live = first;
        proof {
            reveal(Driver::serial_ready);
            broadcast use vstd::map::group_map_lemmas;
            assert(self.serial_ready(index, first)) by {
                assert forall |peer: HostID| #[trigger] self.model().is_member(peer) implies
                    self.model().host_states.index(peer).pending_request == if peer == id {
                        Some((self.sent_packets()[index as int].dst, self.sent_packets()[index as int].model().msg))
                    } else { None } by {
                    assert(before.model().is_member(peer));
                };
            };
        }
        loop
            invariant
                before == *old(self),
                self.valid_provenance(), self.model().maintenance_safe(),
                self.model().same_membership(before.model()), self.serial_ready(index, first_live),
                self.model().host_states.dom() == before.model().host_states.dom(),
                self.extends_execution(&before),
                index < self.sent_packets().len(),
                0 < remaining(self.sent_packets()[index as int].model(), first_live) <= budget,
                self.counter_capacity(budget),
                self.actions().len() + budget == before.actions().len() + TURN_BUDGET,
                before.actions().len() < self.actions().len(),
                self.actions().take(before.actions().len() as int) == before.actions(),
                self.actions()[before.actions().len() as int].starts_stabilization(id),
                live_sends_served(self.actions(), self.model(), before.actions().len(), (self.actions().len() - 1) as nat),
                self.execution().serial_dispatches(before.actions().len(), self.actions().len()),
                forall |t: int| before.actions().len() <= t < self.execution().states.len() ==>
                    #[trigger] self.execution().states[t].same_membership(self.model()),
                forall |peer: HostID| #[trigger] self.model().is_member(peer) ==>
                    self.model().host_states.index(peer).next_request_id + budget
                        <= before.model().host_states.index(peer).next_request_id + TURN_BUDGET,
            decreases budget,
        {
            let ghost prior = *self;
            let (sent, _progress) = self.serial_packet(index, Ghost(first_live), Ghost(budget));
            proof {
                reveal(Driver::serial_ready);
                broadcast use vstd::seq::group_seq_axioms;
                let (rank, used) = _progress@;
                self.chain_execution(prior, before);
                self.model().chain_same_membership(prior.model(), before.model());
                assert(self.actions()[before.actions().len() as int] == prior.actions()[before.actions().len() as int]);
                assert(self.actions().len() + budget - used == before.actions().len() + TURN_BUDGET);
                assert(self.actions().take(before.actions().len() as int) =~= before.actions());
                assert forall |edge: int| before.actions().len() <= edge < self.actions().len()
                    implies match #[trigger] self.actions()[edge].received_origin() {
                        Some(origin) => before.actions().len() <= origin && origin + 1 == edge,
                        None => true,
                    } by {
                    if edge < prior.actions().len() {
                        assert(self.actions()[edge] == prior.actions()[edge]);
                    } else {
                        assert(before.actions().len() < prior.actions().len());
                    }
                };
                assert forall |peer: HostID| #[trigger] self.model().is_member(peer) implies
                    self.model().host_states.index(peer).next_request_id + budget - used
                        <= before.model().host_states.index(peer).next_request_id + TURN_BUDGET by {
                    assert(prior.model().is_member(peer));
                    // Every productive edge consumes at most one counter increment.
                    assert(self.model().host_states.index(peer).next_request_id
                        <= prior.model().host_states.index(peer).next_request_id + used);
                };
                let end = (self.actions().len() - if sent.is_some() { 1nat } else { 0nat }) as nat;
                assert forall |edge: int| before.actions().len() <= edge < end
                    && (#[trigger] self.actions()[edge].sent_packet() matches Some(packet)
                        && self.model().is_member(packet.dst))
                    implies self.actions()[edge + 1].dispatches_send(edge as nat) && edge + 1 < self.actions().len() by {
                    if edge < prior.actions().len() - 1 {
                        assert(self.actions()[edge] == prior.actions()[edge]);
                        assert(self.actions()[edge + 1] == prior.actions()[edge + 1]);
                    } else if edge == prior.actions().len() - 1 {
                        assert(self.actions()[edge] == prior.actions()[edge]);
                        assert(prior.send_origins()[index as int] == edge);
                    } else {
                        assert(self.actions()[edge].sent_packet().is_none());
                    }
                };
                assert forall |t: int| before.actions().len() <= t < self.execution().states.len()
                    implies #[trigger] self.execution().states[t].same_membership(self.model()) by {
                    if t < prior.execution().states.len() {
                        assert(self.execution().states[t] == prior.execution().states[t]);
                        self.execution().states[t].chain_same_membership(prior.model(), self.model());
                    }
                };
                assert forall |edge: int| before.actions().len() <= edge < end
                    && (#[trigger] self.actions()[edge].sent_packet() matches Some(packet)
                        && self.execution().states[edge + 1].is_member(packet.dst))
                    implies self.actions()[edge + 1].dispatches_send(edge as nat) && edge + 1 < self.actions().len() by {
                    assert(self.execution().states[edge + 1].same_membership(self.model()));
                    let packet = self.actions()[edge].sent_packet().unwrap();
                    assert(self.model().is_member(packet.dst));
                };
                first_live = rank;
                budget = (budget - used) as nat;
            }
            match sent {
                Some(next) => index = next,
                None => {
                    assert(self.model().same_membership(before.model()));
                    assert(self.extends_execution(&before));
                    assert(self.actions().take(before.actions().len() as int) == before.actions());
                    assert(before.actions().len() < self.actions().len() <= before.actions().len() + TURN_BUDGET);
                    assert(self.actions()[before.actions().len() as int].starts_stabilization(id));
                    assert(live_sends_served(self.actions(), self.model(), before.actions().len(), self.actions().len()));
                    assert forall |t: int| before.actions().len() <= t < self.execution().states.len()
                        implies #[trigger] self.execution().states[t].same_membership(before.model()) by {
                        self.execution().states[t].chain_same_membership(self.model(), before.model());
                    };
                    return;
                },
            }
        }
    }
}

}
