//! In-memory dispatcher for maintenance events.

use super::{is_live_host, CounterExhausted, Delivery, DiscardReason, HostState, Message, Packet};
use crate::{ring::HostID, system::{SpecState, SystemAction}};
use std::collections::HashMap;
use vstd::prelude::*;

#[cfg(test)]
mod tests;

mod membership;
pub(super) mod serial;

#[cfg(verus_keep_ghost)]
use super::{
    proofs::{history_can_deliver, model_history, model_history_push, model_hosts_insert},
    refinement::{model_hosts, model_packet, refines_delivery, refines_step},
};
#[cfg(verus_keep_ghost)]
use crate::{hosts::HostAction, system::FiniteExecution};

verus! {

#[derive(Clone, Copy)]
pub(crate) enum Event {
    Stabilize,
    Deliver { sent_index: usize },
    Timeout { request_id: u64 },
}

#[derive(Debug)]
pub(crate) enum Outcome {
    Ignored,
    Discarded(DiscardReason),
    Applied { sent_index: Option<usize> },
}

#[derive(Clone, Copy)]
pub(super) struct RequestTimer {
    pub(super) host: HostID,
    pub(super) peer: HostID,
    pub(super) request_id: u64,
}

impl RequestTimer {
    pub(super) fn for_packet(packet: Packet) -> (timer: Option<Self>)
        ensures match timer {
            Some(timer) => timer.host == packet.src && timer.peer == packet.dst
                && packet.msg.model().query_id() == Some(timer.request_id as nat),
            None => packet.msg.model().query_id().is_none(),
        },
    {
        match packet.msg.query_id() {
            Some(request_id) => Some(Self { host: packet.src, peer: packet.dst, request_id }),
            None => None,
        }
    }
}

pub(super) enum TimerStatus {
    Waiting,
    Retired,
    Ready,
}

impl Event {
    pub(crate) open spec fn labels(
        self, outcome: Result<Outcome, CounterExhausted>, id: HostID, label: SystemAction,
        send_origins: Seq<nat>,
    ) -> bool {
        match outcome {
            Ok(Outcome::Ignored) | Err(_) => label == SystemAction::Stutter,
            Ok(Outcome::Discarded(reason)) => match (self, label) {
                (Self::Deliver { sent_index }, SystemAction::Host {
                    id: actor, action, sent: None, received_from: Some(origin),
                }) => actor == id && (sent_index as nat) < send_origins.len()
                    && origin == send_origins[sent_index as int]
                    && (action.received_packet() matches Some(packet) && action == reason.model(packet)),
                _ => false,
            },
            Ok(Outcome::Applied { .. }) => match label {
                SystemAction::Host { id: actor, action, received_from, .. } =>
                    actor == id && match self {
                        Self::Stabilize => action is StartStabilize && received_from.is_none(),
                        Self::Timeout { .. } => action is Timeout && received_from.is_none(),
                        Self::Deliver { sent_index } =>
                            action is HandlePacket && (sent_index as nat) < send_origins.len()
                                && received_from == Some(send_origins[sent_index as int]),
                    },
                _ => false,
            },
        }
    }
}

/// Keeps a sent-packet history. Delivery by index permits delay, duplication, and reordering.
pub(crate) struct Driver {
    hosts: HashMap<u64, HostState>,
    history: Vec<Packet>,
    actions: Ghost<Seq<SystemAction>>,
    send_edges: Ghost<Seq<nat>>,
    states: Ghost<Seq<SpecState>>,
}

impl Driver {
    pub(crate) closed spec fn model(&self) -> SpecState {
        SpecState::from_parts(model_hosts(self.hosts@), model_history(self.history@))
    }

    pub(crate) closed spec fn actions(&self) -> Seq<SystemAction> {
        self.actions@
    }

    pub(crate) closed spec fn state_history(&self) -> Seq<SpecState> {
        self.states@
    }

    pub(crate) open spec fn execution(&self) -> FiniteExecution {
        FiniteExecution { states: self.state_history(), actions: self.actions() }
    }

    pub(crate) open spec fn extends_execution(&self, before: &Self) -> bool {
        before.execution().states.len() <= self.execution().states.len()
            && before.actions().len() <= self.actions().len()
            && self.execution().states.take(before.execution().states.len() as int) == before.execution().states
            && self.actions().take(before.actions().len() as int) == before.actions()
            && self.execution().states.len() == self.actions().len() + 1
            && self.execution().states.last() == self.model()
            && (before.execution().is_valid() ==> self.execution().is_valid())
    }

    pub(in crate::implementation) proof fn chain_execution(&self, middle: Self, prior: Self)
        requires self.extends_execution(&middle),
            middle == prior || middle.extends_execution(&prior),
        ensures self.extends_execution(&prior),
    {
        broadcast use vstd::seq::group_seq_axioms;
        assert(self.execution().states.take(prior.execution().states.len() as int) =~= prior.execution().states);
        assert(self.actions().take(prior.actions().len() as int) =~= prior.actions());
    }

    pub(in crate::implementation) proof fn carry_service(&self, before: Self, end: nat)
        requires
            self.extends_execution(&before),
            before.execution().states.len() == before.actions().len() + 1,
            end <= self.actions().len(),
            before.execution().serves_live_sends(0, before.actions().len()),
            self.execution().serves_live_sends(before.actions().len(), end),
        ensures self.execution().serves_live_sends(0, end),
    {
        broadcast use vstd::seq::group_seq_axioms;
        let trace = self.execution();
        let old_trace = before.execution();
        assert forall |edge: int| 0 <= edge < end
            && (#[trigger] trace.actions[edge].sent_packet() matches Some(packet)
                && trace.states[edge + 1].is_member(packet.dst))
            implies edge + 1 < trace.actions.len() && trace.actions[edge + 1].dispatches_send(edge as nat) by {
            if edge < old_trace.actions.len() {
                assert(trace.actions[edge] == old_trace.actions[edge]);
                assert(trace.states[edge + 1] == old_trace.states[edge + 1]);
                assert(edge + 1 < old_trace.actions.len());
                assert(trace.actions[edge + 1] == old_trace.actions[edge + 1]);
            }
        };
    }

    pub(in crate::implementation) proof fn extends_own_execution(&self)
        requires self.execution().states.len() == self.actions().len() + 1,
            self.execution().states.last() == self.model(),
        ensures self.extends_execution(self),
    {
        broadcast use vstd::seq::group_seq_axioms;
        assert(self.execution().states.take(self.execution().states.len() as int) =~= self.execution().states);
        assert(self.actions().take(self.actions().len() as int) =~= self.actions());
    }

    pub(crate) closed spec fn send_origins(&self) -> Seq<nat> {
        self.send_edges@
    }

    pub(crate) closed spec fn sent_packets(&self) -> Seq<Packet> {
        self.history@
    }

    pub(crate) open spec fn delivery_has_current_reply(&self, event: Event) -> bool {
        match event {
            Event::Deliver { sent_index } if sent_index < self.sent_packets().len() =>
                self.model().has_current_stabilization_reply(Some(self.sent_packets()[sent_index as int].model())),
            _ => true,
        }
    }

    pub(crate) closed spec fn valid_provenance(&self) -> bool {
        self.send_edges@.len() == self.history@.len()
            && forall |index: int| 0 <= index < self.history@.len() ==> {
                let edge = #[trigger] self.send_edges@[index];
                edge < self.actions@.len()
                    && self.actions@[edge as int].sent_packet() == Some(self.history@[index].model())
            }
            && forall |earlier: int, later: int|
                #![trigger self.send_edges@[earlier], self.send_edges@[later]]
                0 <= earlier < later < self.send_edges@.len()
                    ==> self.send_edges@[earlier] < self.send_edges@[later]
    }

    pub(crate) fn new(hosts: HashMap<u64, HostState>) -> (driver: Self)
        ensures
            driver.actions().len() == 0,
            driver.sent_packets().len() == 0,
            driver.valid_provenance(),
            driver.execution().states == seq![driver.model()],
            driver.model() == SpecState::from_parts(model_hosts(hosts@), Set::empty()),
    {
        let ghost initial = SpecState::from_parts(model_hosts(hosts@), Set::empty());
        let ghost states = seq![initial];
        let driver = Self {
            hosts,
            history: Vec::new(),
            actions: Ghost(Seq::empty()),
            send_edges: Ghost(Seq::empty()),
            states: Ghost(states),
        };
        proof {
            let projected = driver.history@.map_values(|packet: Packet| packet.model());
            projected.to_set_ensures();
            assert(model_history(driver.history@) =~= Set::empty());
        }
        driver
    }

    pub(super) proof fn sent_origin(&self, index: usize)
        requires self.valid_provenance(), index < self.sent_packets().len(),
        ensures
            index < self.send_origins().len(),
            ({
                let origin = self.send_origins()[index as int];
                origin < self.actions().len()
                    && self.actions()[origin as int].sent_packet() == Some(self.sent_packets()[index as int].model())
            }),
    {
    }

    pub(super) fn sent_packet(&self, sent_index: usize) -> (packet: Packet)
        requires sent_index < self.sent_packets().len(),
        ensures
            packet == self.sent_packets()[sent_index as int],
            self.valid_provenance() ==>
                self.actions()[self.send_origins()[sent_index as int] as int].sent_packet() == Some(packet.model()),
    {
        self.history[sent_index]
    }

    pub(super) fn host(&self, id: HostID) -> (result: Option<&HostState>)
        ensures match result {
            Some(host) => self.model().host_states.contains_key(id)
                && host.model() == self.model().host_states.index(id),
            None => !self.model().host_states.contains_key(id),
        },
    {
        broadcast use Set::lemma_map_by_contains;
        self.hosts.get(&id.value)
    }

    /// An unhandled trigger must wait for its live recipient to finish its current query.
    pub(super) open spec fn deferred(&self, packet: Packet) -> bool {
        let states = self.model().host_states;
        packet.model().rectify_trigger() matches Some(trigger)
            && states.contains_key(packet.dst) && {
                let host = states.index(packet.dst);
                host.id() == packet.dst && host.is_live && host.pending_request.is_some()
                    && !host.handled_rectify_trigger(trigger)
            }
    }

    pub(super) fn delivery_deferred(&self, packet: Packet) -> (deferred: bool)
        ensures deferred == self.deferred(packet),
    {
        broadcast use Set::lemma_map_by_contains;
        if let Message::RectifyTrigger { trigger_id } = packet.msg {
            if let Some(host) = self.hosts.get(&packet.dst.value) {
                return host.id.value == packet.dst.value && host.is_live
                    && host.pending_request.is_some() && !host.has_handled_trigger(packet.src, trigger_id);
            }
        }
        false
    }

    pub(super) open spec fn timer_current(&self, timer: RequestTimer) -> bool {
        let states = self.model().host_states;
        states.contains_key(timer.host) && {
            let host = states.index(timer.host);
            host.id() == timer.host && host.is_live()
                && (host.pending_request matches Some((peer, request))
                    && peer == timer.peer && request.query_id() == Some(timer.request_id as nat))
        }
    }

    pub(super) fn timer_status(&self, timer: RequestTimer) -> (status: TimerStatus)
        ensures
            (status is Retired) == !self.timer_current(timer),
            (status is Ready) == (self.timer_current(timer) && !self.model().is_member(timer.peer)),
    {
        broadcast use Set::lemma_map_by_contains;
        let host = match self.hosts.get(&timer.host.value) {
            Some(host) if host.id.value == timer.host.value && host.is_live => host,
            _ => return TimerStatus::Retired,
        };
        match host.pending_request {
            Some((peer, request))
                if peer.value == timer.peer.value && request.query_id() == Some(timer.request_id) =>
            {
                if is_live_host(&self.hosts, peer) {
                    TimerStatus::Waiting
                } else {
                    TimerStatus::Ready
                }
            },
            _ => TimerStatus::Retired,
        }
    }

    pub(crate) open spec fn transition(&self, id: HostID, event: Event)
        -> Option<(crate::hosts::HostState, Option<crate::hosts::Packet>)>
    {
        let states = self.model().host_states;
        if !states.contains_key(id) || states.index(id).id != id {
            None
        } else {
            let host = states.index(id);
            match event {
                Event::Stabilize => host.stabilize_from_successor_req(),
                Event::Timeout { request_id } =>
                    if host.pending_request matches Some((_, msg)) && msg.query_id() == Some(request_id as nat) {
                        host.handle_timeout(states)
                    } else {
                        None
                    },
                Event::Deliver { sent_index } => {
                    if sent_index < self.sent_packets().len() {
                        host.packet_transition(self.sent_packets()[sent_index as int].model())
                    } else {
                        None
                    }
                },
            }
        }
    }

    pub(crate) open spec fn duplicate_notification(&self, id: HostID, event: Event) -> bool {
        event matches Event::Deliver { sent_index } && sent_index < self.sent_packets().len()
            && (self.sent_packets()[sent_index as int].model().rectify_trigger() matches Some(trigger)
                && self.sent_packets()[sent_index as int].dst == id
                && self.model().is_member(id) && self.model().host_states.index(id).id() == id
                && self.model().host_states.index(id).handled_rectify_trigger(trigger))
    }

    pub(crate) open spec fn completes(
        &self, before: &Self, id: HostID, event: Event, result: Result<Outcome, CounterExhausted>,
    ) -> bool {
        &&& (if let Some((next, packet)) = before.transition(id, event) {
            if next.next_request_id <= u64::MAX {
                self.model().host_states == before.model().host_states.insert(id, next)
                    && match result {
                        Ok(Outcome::Applied { sent_index: Some(index) }) => index < self.sent_packets().len()
                            && packet == Some(self.sent_packets()[index as int].model()),
                        Ok(Outcome::Applied { sent_index: None }) => packet.is_none(),
                        _ => false,
                    }
            } else {
                result is Err
            }
        } else {
            !matches!(result, Ok(Outcome::Applied { .. })) && result is Ok
        })
        &&& (event is Deliver && !before.model().is_member(id) ==> matches!(result, Ok(Outcome::Ignored)))
    }

    pub(crate) fn step(&mut self, id: HostID, event: Event) -> (result: Result<Outcome, CounterExhausted>)
        requires old(self).valid_provenance(),
        ensures
            final(self).valid_provenance(),
            final(self).execution().states == old(self).execution().states.push(final(self).model()),
            old(self).execution().states.last() == old(self).model()
                && old(self).execution().states.len() == old(self).actions().len() + 1
                && old(self).delivery_has_current_reply(event) ==> final(self).extends_execution(old(self)),
            final(self).completes(old(self), id, event, result),
            old(self).duplicate_notification(id, event) ==>
                matches!(result, Ok(Outcome::Discarded(DiscardReason::DuplicateRectifyTrigger))),
            final(self).model().next(old(self).model()),
            final(self).model().same_membership(old(self).model()),
            old(self).delivery_has_current_reply(event) ==>
                final(self).model().next_non_join_with_current_replies(old(self).model()),
            final(self).sent_packets().take(old(self).sent_packets().len() as int) == old(self).sent_packets(),
            !matches!(result, Ok(Outcome::Applied { .. })) ==> final(self).model() == old(self).model(),
            ({
                let edge = old(self).actions().len();
                let action = final(self).actions()[edge as int];
                final(self).actions() == old(self).actions().push(action)
                    && final(self).model().next_with_action(old(self).model(), action)
                    && action.has_valid_origin(edge, |t: nat| old(self).actions()[t as int])
                    && event.labels(result, id, action, old(self).send_origins())
                    && action.sent_packet().is_some()
                        == matches!(result, Ok(Outcome::Applied { sent_index: Some(_) }))
            }),
            match result {
                Ok(Outcome::Applied { sent_index: Some(index) }) =>
                    index == old(self).sent_packets().len()
                        && index == old(self).send_origins().len()
                        && final(self).sent_packets().len() == index + 1
                        && final(self).send_origins() == old(self).send_origins().push(old(self).actions().len())
                        && final(self).delivery_has_current_reply(Event::Deliver { sent_index: index }),
                _ => final(self).sent_packets() == old(self).sent_packets()
                    && final(self).send_origins() == old(self).send_origins(),
            },
    {
        let ghost history = self.history@;
        let ghost actions = self.actions@;
        let ghost send_edges = self.send_edges@;
        let ghost trace = self.execution();
        let (result, Ghost(action)) = self.dispatch(id, event);
        let ghost edge = actions.len();
        self.actions = Ghost(actions.push(action));
        self.states = Ghost(trace.states.push(self.model()));
        if let Ok(Outcome::Applied { sent_index: Some(_) }) = result {
            self.send_edges = Ghost(send_edges.push(edge));
        }
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            if old(self).delivery_has_current_reply(event) {
                self.model().label_non_join_with_current_reply(old(self).model(), action);
                if trace.states.last() == old(self).model() && trace.is_valid() {
                    let extended = trace.append_transition(self.model(), action);
                    assert(extended == self.execution());
                }
            }
            assert(self.execution().states.take(trace.states.len() as int) =~= trace.states);
            assert(self.actions().take(trace.actions.len() as int) =~= trace.actions);
            assert forall |index: int| 0 <= index < self.history@.len() implies ({
                let origin = #[trigger] self.send_edges@[index];
                origin < self.actions@.len()
                    && self.actions@[origin as int].sent_packet() == Some(self.history@[index].model())
            }) by {
                if index < history.len() {
                    assert(send_edges[index] < actions.len());
                }
            }
            assert forall |earlier: int, later: int|
                #![trigger self.send_edges@[earlier], self.send_edges@[later]]
                0 <= earlier < later < self.send_edges@.len()
                implies self.send_edges@[earlier] < self.send_edges@[later] by {
                if later < send_edges.len() {
                    assert(send_edges[earlier] < send_edges[later]);
                } else {
                    assert(send_edges[earlier] < actions.len());
                }
            }
        }
        result
    }

    fn dispatch(&mut self, id: HostID, event: Event)
        -> (dispatch: (Result<Outcome, CounterExhausted>, Ghost<SystemAction>))
        requires old(self).valid_provenance(),
        ensures
            final(self).completes(old(self), id, event, dispatch.0),
            old(self).duplicate_notification(id, event) ==>
                matches!(dispatch.0, Ok(Outcome::Discarded(DiscardReason::DuplicateRectifyTrigger))),
            final(self).actions@ == old(self).actions@,
            final(self).send_edges@ == old(self).send_edges@,
            final(self).states@ == old(self).states@,
            final(self).model().next(old(self).model()),
            final(self).model().same_membership(old(self).model()),
            final(self).model().next_with_action(old(self).model(), dispatch.1@),
            dispatch.1@.has_valid_origin(old(self).actions@.len(), |t: nat| old(self).actions@[t as int]),
            event.labels(dispatch.0, id, dispatch.1@, old(self).send_origins()),
            (old(self).delivery_has_current_reply(event) ==> match dispatch.1@ {
                SystemAction::Host { id, action, .. } =>
                    (final(self).model().is_member(id) ==> old(self).model().is_member(id))
                        && old(self).model().has_current_stabilization_reply(action.received_packet()),
                _ => true,
            }),
            !matches!(dispatch.0, Ok(Outcome::Applied { .. })) ==> final(self).model() == old(self).model(),
            match dispatch.0 {
                Ok(Outcome::Applied { sent_index: Some(index) }) =>
                    index == old(self).history@.len()
                        && final(self).history@.len() == index + 1
                        && final(self).history@.take(index as int) == old(self).history@
                        && dispatch.1@.sent_packet() == Some(final(self).history@[index as int].model())
                        && final(self).delivery_has_current_reply(Event::Deliver { sent_index: index }),
                _ => final(self).history@ == old(self).history@ && dispatch.1@.sent_packet().is_none(),
            },
    {
        broadcast use Set::lemma_map_by_contains;
        let ghost before = self.model();
        let ghost states = model_hosts(self.hosts@);
        let ghost history = self.history@;
        proof {
            before.label_stutter();
        }
        let host = match self.hosts.get(&id.value) {
            Some(host) if host.id.value == id.value => host,
            _ => return (Ok(Outcome::Ignored), Ghost(SystemAction::Stutter)),
        };

        proof {
            broadcast use Set::lemma_map_by_contains;
            assert(states.contains_key(id));
            assert(states.index(id) == host.model());
            assert(old(self).model().host_states.index(id) == host.model());
        }
        let ghost mut received_from = None::<nat>;
        let ghost action;
        let result = match event {
            Event::Stabilize => {
                proof { action = HostAction::StartStabilize; }
                let result = host.stabilize_from_successor_req();
                assert(refines_step(result, *host, states, action));
                result
            },
            Event::Timeout { request_id } => {
                proof { action = HostAction::Timeout; }
                let result = host.handle_timeout(&self.hosts, request_id);
                assert(refines_step(result, *host, states, action));
                result
            },
            Event::Deliver { sent_index } => {
                if sent_index >= self.history.len() {
                    return (Ok(Outcome::Ignored), Ghost(SystemAction::Stutter));
                }
                let packet = self.history[sent_index];
                proof {
                    history_can_deliver(history, sent_index as int);
                    let edge = self.send_edges@[sent_index as int];
                    assert(self.actions@[edge as int].sent_packet() == Some(packet.model()));
                    received_from = Some(edge);
                    action = HostAction::HandlePacket { packet: packet.model() };
                }
                let delivery = host.receive(packet);
                assert(!host.is_live ==> matches!(delivery, Ok(Delivery::Ignored)));
                assert(packet.dst != id || !host.is_live
                    || host.model().is_stale_reply(packet.model())
                    || (packet.model().rectify_trigger() matches Some(trigger)
                        && host.model().handled_rectify_trigger(trigger))
                    || super::refinement::executes(
                        match delivery {
                            Ok(Delivery::Handled(next, sent)) => Ok(Some((next, sent))),
                            Ok(Delivery::Ignored) => Ok(None),
                            Ok(Delivery::Discarded(_)) => arbitrary(),
                            Err(error) => Err(error),
                        },
                        old(self).transition(id, event),
                    ));
                assert(refines_delivery(delivery, *host, states, packet.model()));
                match delivery {
                    Ok(Delivery::Handled(next, sent)) => {
                        assert(refines_step(Ok(Some((next, sent))), *host, states, action));
                        Ok(Some((next, sent)))
                    },
                    Ok(Delivery::Ignored) => Ok(None),
                    Ok(Delivery::Discarded(reason)) => {
                        let ghost discard = reason.model(packet.model());
                        proof {
                            before.label_maintenance_step(id, host.model(), discard, None, received_from);
                            assert(states.insert(id, host.model()) =~= states);
                        }
                        return (
                            Ok(Outcome::Discarded(reason)),
                            Ghost(SystemAction::Host { id, action: discard, sent: None, received_from }),
                        );
                    },
                    Err(error) => Err(error),
                }
            },
        };
        proof {
            assert(refines_step(result, *host, states, action));
        }
        let (next, sent) = match result {
            Ok(Some(transition)) => transition,
            Ok(None) => return (Ok(Outcome::Ignored), Ghost(SystemAction::Stutter)),
            Err(error) => return (Err(error), Ghost(SystemAction::Stutter)),
        };

        let ghost label = SystemAction::Host { id, action, sent: model_packet(sent), received_from };
        proof {
            before.label_maintenance_step(id, next.model(), action, model_packet(sent), received_from);
            model_hosts_insert(self.hosts@, id, next);
            if let Some(packet) = model_packet(sent) {
                if let Some((peer, snapshot)) = packet.stabilization_reply() {
                    assert(peer == id && next.model().is_live() && next.model().successors() == snapshot);
                }
            }
        }
        self.hosts.insert(id.value, next);
        let sent_index = match sent {
            Some(packet) => {
                let index = self.history.len();
                proof {
                    model_history_push(history, packet);
                    assert(history.push(packet).take(index as int) =~= history);
                }
                self.history.push(packet);
                Some(index)
            },
            None => None,
        };
        (Ok(Outcome::Applied { sent_index }), Ghost(label))
    }
}

} // verus!
