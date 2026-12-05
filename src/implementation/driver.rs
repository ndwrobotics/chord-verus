//! In-memory dispatcher for maintenance and membership events.

use super::{CounterExhausted, Delivery, DiscardReason, HostState, Packet};
use crate::{
    hosts::R,
    ring::{between_exec, HostID},
    system::SystemAction,
};
use std::collections::HashMap;
use vstd::prelude::*;

mod routing;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use super::{
    proofs::{history_can_deliver, model_history, model_history_push, model_hosts_insert},
    refinement::{
        discard_reason, executes, executes_delivery, local_failure, model_hosts, model_packet, packet_transition,
        refines_delivery, refines_step, timer_transition,
    },
};
#[cfg(verus_keep_ghost)]
use crate::{hosts::{self, HostAction}, ring::{between, M}, system::SpecState};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

pub(crate) enum Event {
    Stabilize,
    Deliver { sent_index: usize },
    Timeout { request_id: u64 },
    Register,
    Join { contact: HostID },
    Fail,
}

#[derive(Debug)]
pub(crate) enum Outcome {
    Ignored,
    Discarded(DiscardReason),
    Applied { sent_index: Option<usize> },
}

impl Event {
    pub(crate) open spec fn labels(
        self, outcome: Result<Outcome, CounterExhausted>, id: HostID, label: SystemAction,
        history: Seq<Packet>, send_origins: Seq<nat>,
    ) -> bool {
        match outcome {
            Ok(Outcome::Ignored) | Err(_) => label == SystemAction::Stutter,
            Ok(Outcome::Discarded(reason)) => match (self, label) {
                (Self::Deliver { sent_index }, SystemAction::Host {
                    id: actor, action, sent: None, received_from: Some(origin),
                }) => actor == id && (sent_index as nat) < history.len()
                    && origin == send_origins[sent_index as int]
                    && action == reason.model(history[sent_index as int].model()),
                _ => false,
            },
            Ok(Outcome::Applied { .. }) => match label {
                SystemAction::Host { id: actor, action, received_from, .. } =>
                    actor == id && match self {
                        Self::Stabilize => action is StartStabilize && received_from.is_none(),
                        Self::Timeout { .. } => action is Timeout && received_from.is_none(),
                        Self::Deliver { sent_index } => (sent_index as nat) < history.len()
                            && action == (HostAction::HandlePacket { packet: history[sent_index as int].model() })
                            && received_from == Some(send_origins[sent_index as int]),
                        Self::Join { contact } => action == (HostAction::Join { contact }) && received_from.is_none(),
                        Self::Fail => action is Fail && received_from.is_none(),
                        Self::Register => false,
                    },
                SystemAction::Register { id: registered } => self is Register && registered == id,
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
}

impl Driver {
    pub(crate) closed spec fn model(&self) -> SpecState {
        SpecState::from_parts(model_hosts(self.hosts@), model_history(self.history@))
    }

    pub(crate) closed spec fn sent_packets(&self) -> Seq<Packet> {
        self.history@
    }

    pub(crate) closed spec fn actions(&self) -> Seq<SystemAction> {
        self.actions@
    }

    pub(crate) closed spec fn send_origins(&self) -> Seq<nat> {
        self.send_edges@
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

    /// Starts with four live positions in clockwise order and an empty packet history.
    pub(crate) fn bootstrap() -> (driver: Self)
        ensures
            driver.model().init(),
            driver.model().is_ideal(),
            driver.actions().len() == 0,
            driver.valid_provenance(),
    {
        let a = HostID::new(0);
        let b = HostID::new(10);
        let c = HostID::new(20);
        let d = HostID::new(30);
        proof {
            assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
            HostID::from_in_range(0);
            HostID::from_in_range(10);
            HostID::from_in_range(20);
            HostID::from_in_range(30);
        }
        let first = HostState::new(a, [b, c, d], d);
        let second = HostState::new(b, [c, d, a], a);
        let third = HostState::new(c, [d, a, b], b);
        let fourth = HostState::new(d, [a, b, c], c);

        let mut hosts = HashMap::new();
        proof { model_hosts_insert(hosts@, a, first); }
        hosts.insert(a.value, first);
        proof { model_hosts_insert(hosts@, b, second); }
        hosts.insert(b.value, second);
        proof { model_hosts_insert(hosts@, c, third); }
        hosts.insert(c.value, third);
        proof { model_hosts_insert(hosts@, d, fourth); }
        hosts.insert(d.value, fourth);

        let driver = Self::new(hosts);
        proof {
            broadcast use vstd::map::group_map_lemmas;
            broadcast use vstd::seq::group_seq_axioms;
            broadcast use Set::lemma_map_by_contains;
            let state = driver.model();
            assert(state.host_states.dom() =~= set![a, b, c, d]);
            assert(state.host_states.index(a).successors() =~= seq![b, c, d]);
            assert(state.host_states.index(b).successors() =~= seq![c, d, a]);
            assert(state.host_states.index(c).successors() =~= seq![d, a, b]);
            assert(state.host_states.index(d).successors() =~= seq![a, b, c]);
            state.init_four_node_ring(a, b, c, d);
            state.four_node_ring_is_ideal(a, b, c, d);
        }
        driver
    }

    pub(crate) fn new(hosts: HashMap<u64, HostState>) -> (driver: Self)
        ensures
            driver.actions().len() == 0,
            driver.sent_packets().len() == 0,
            driver.valid_provenance(),
            driver.model() == SpecState::from_parts(model_hosts(hosts@), Set::empty()),
    {
        let driver = Self {
            hosts,
            history: Vec::new(),
            actions: Ghost(Seq::empty()),
            send_edges: Ghost(Seq::empty()),
        };
        proof {
            let projected = driver.history@.map_values(|packet: Packet| packet.model());
            projected.to_set_ensures();
            assert(projected.to_set() =~= Set::empty());
        }
        driver
    }

    /// Caller-supplied maps can contain raw keys outside the identifier space.
    pub(crate) open spec fn has_valid_registered_keys(&self) -> bool {
        forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) ==> id.well_formed()
    }

    pub(crate) open spec fn transition(&self, id: HostID, event: Event)
        -> Option<(hosts::HostState, Option<hosts::Packet>)>
    {
        let states = self.model().host_states;
        let host = states.index(id);
        if !states.contains_key(id) || host.id() != id {
            None
        } else {
            match event {
                Event::Stabilize => host.stabilize_from_successor_req(),
                Event::Timeout { request_id } => timer_transition(host, states, request_id),
                Event::Deliver { sent_index } if sent_index < self.sent_packets().len() =>
                    packet_transition(host, states, self.sent_packets()[sent_index as int].model()),
                Event::Join { contact } => match host.join(states, contact) {
                    Some(next) => Some((next, None)),
                    None => None,
                },
                Event::Fail if !host.is_live()
                    || (self.has_valid_registered_keys() && self.model().failure_guard(id)) =>
                    match local_failure(host, states) {
                        Some(next) => Some((next, None)),
                        None => None,
                    },
                _ => None,
            }
        }
    }

    pub(crate) open spec fn expected_discard(&self, id: HostID, event: Event) -> Option<DiscardReason> {
        let states = self.model().host_states;
        match event {
            Event::Deliver { sent_index } if sent_index < self.sent_packets().len()
                && states.contains_key(id) && states.index(id).id() == id =>
                discard_reason(states.index(id), self.sent_packets()[sent_index as int].model()),
            _ => None,
        }
    }

    /// Connects the supplied event to the outcome, including disabled and exhausted actions.
    pub(crate) open spec fn completes(
        &self, before: &Self, id: HostID, event: Event, result: Result<Outcome, CounterExhausted>,
    ) -> bool {
        if event is Register {
            if before.model().host_states.contains_key(id) {
                matches!(result, Ok(Outcome::Ignored))
            } else {
                matches!(result, Ok(Outcome::Applied { sent_index: None }))
            }
        } else if let Some(reason) = before.expected_discard(id, event) {
            result matches Ok(Outcome::Discarded(actual)) && actual == reason
        } else {
            match before.transition(id, event) {
                Some((next, _)) if !(event is Fail) && next.next_request_id > u64::MAX => result is Err,
                Some((next, sent)) =>
                    self.model().host_states == before.model().host_states.insert(id, next)
                        && match result {
                            Ok(Outcome::Applied { sent_index: Some(index) }) =>
                                index < self.sent_packets().len()
                                    && sent == Some(self.sent_packets()[index as int].model()),
                            Ok(Outcome::Applied { sent_index: None }) => sent.is_none(),
                            _ => false,
                        },
                None => matches!(result, Ok(Outcome::Ignored)),
            }
        }
    }

    pub(crate) fn step(&mut self, id: HostID, event: Event) -> (result: Result<Outcome, CounterExhausted>)
        requires old(self).valid_provenance(),
        ensures
            final(self).valid_provenance(),
            final(self).completes(old(self), id, event, result),
            final(self).model().next(old(self).model()),
            !matches!(result, Ok(Outcome::Applied { .. })) ==> final(self).model() == old(self).model(),
            ({
                let edge = old(self).actions().len();
                let action = final(self).actions()[edge as int];
                final(self).actions() == old(self).actions().push(action)
                    && final(self).model().next_with_action(old(self).model(), action)
                    && action.has_valid_origin(edge, |t: nat| old(self).actions()[t as int])
                    && event.labels(result, id, action, old(self).sent_packets(), old(self).send_origins())
                    && action.sent_packet().is_some()
                        == matches!(result, Ok(Outcome::Applied { sent_index: Some(_) }))
            }),
            match result {
                Ok(Outcome::Applied { sent_index: Some(index) }) =>
                    index == old(self).sent_packets().len()
                        && final(self).sent_packets().len() == index + 1
                        && final(self).sent_packets().take(index as int) == old(self).sent_packets()
                        && final(self).send_origins() == old(self).send_origins().push(old(self).actions().len()),
                _ => final(self).send_origins() == old(self).send_origins()
                    && final(self).sent_packets() == old(self).sent_packets(),
            },
    {
        let ghost history = self.history@;
        let ghost actions = self.actions@;
        let ghost send_edges = self.send_edges@;
        let (result, Ghost(action)) = self.dispatch(id, event);
        let ghost edge = actions.len();
        self.actions = Ghost(actions.push(action));
        if let Ok(Outcome::Applied { sent_index: Some(_) }) = result {
            self.send_edges = Ghost(send_edges.push(edge));
        }
        proof {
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
            final(self).actions@ == old(self).actions@,
            final(self).send_edges@ == old(self).send_edges@,
            final(self).model().next(old(self).model()),
            final(self).model().next_with_action(old(self).model(), dispatch.1@),
            dispatch.1@.has_valid_origin(old(self).actions@.len(), |t: nat| old(self).actions@[t as int]),
            event.labels(dispatch.0, id, dispatch.1@, old(self).sent_packets(), old(self).send_origins()),
            !matches!(dispatch.0, Ok(Outcome::Applied { .. })) ==> final(self).model() == old(self).model(),
            match dispatch.0 {
                Ok(Outcome::Applied { sent_index: Some(index) }) =>
                    index == old(self).history@.len()
                        && final(self).history@.len() == index + 1
                        && final(self).history@.take(index as int) == old(self).history@
                        && dispatch.1@.sent_packet() == Some(final(self).history@[index as int].model()),
                _ => final(self).history@ == old(self).history@ && dispatch.1@.sent_packet().is_none(),
            },
    {
        let ghost before = self.model();
        let ghost states = model_hosts(self.hosts@);
        let ghost history = self.history@;
        proof {
            before.label_stutter();
        }
        if let Event::Register = event {
            if self.hosts.contains_key(&id.value) {
                return (Ok(Outcome::Ignored), Ghost(SystemAction::Stutter));
            }
            let next = HostState::inactive(id);
            proof {
                broadcast use Set::lemma_map_by_contains;
                before.label_registration(id, next.model());
                model_hosts_insert(self.hosts@, id, next);
            }
            self.hosts.insert(id.value, next);
            return (Ok(Outcome::Applied { sent_index: None }), Ghost(SystemAction::Register { id }));
        }

        let host = match self.host(id) {
            Some(host) if host.id.value == id.value => host,
            _ => return (Ok(Outcome::Ignored), Ghost(SystemAction::Stutter)),
        };

        proof {
            assert(states.contains_key(id));
            assert(states.index(id) == host.model());
        }
        let ghost mut received_from = None::<nat>;
        let ghost action;
        let result = match event {
            Event::Register => return (Ok(Outcome::Ignored), Ghost(SystemAction::Stutter)),
            Event::Join { contact } => {
                proof { action = HostAction::Join { contact }; }
                match host.join(&self.hosts, contact) {
                    Some(next) => Ok(Some((next, None))),
                    None => Ok(None),
                }
            },
            Event::Fail => {
                proof { action = HostAction::Fail; }
                match host.fail(&self.hosts) {
                    Some(next) if !host.is_live || self.failure_allowed(id) => Ok(Some((next, None))),
                    _ => Ok(None),
                }
            },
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
                let delivery = host.receive(&self.hosts, packet);
                assert(refines_delivery(delivery, *host, states, packet.model()));
                assert(executes_delivery(delivery, host.model(), states, packet.model()));
                match delivery {
                    Ok(Delivery::Handled(next, sent)) => {
                        assert(refines_step(Ok(Some((next, sent))), *host, states, action));
                        Ok(Some((next, sent)))
                    },
                    Ok(Delivery::Ignored) => Ok(None),
                    Ok(Delivery::Discarded(reason)) => {
                        let ghost discard = reason.model(packet.model());
                        proof {
                            before.label_host_step(id, host.model(), discard, None, received_from);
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
            assert(self.expected_discard(id, event).is_none());
            assert(executes(result, self.transition(id, event)));
        }
        let (next, sent) = match result {
            Ok(Some(transition)) => transition,
            Ok(None) => return (Ok(Outcome::Ignored), Ghost(SystemAction::Stutter)),
            Err(error) => return (Err(error), Ghost(SystemAction::Stutter)),
        };

        let ghost label = SystemAction::Host { id, action, sent: model_packet(sent), received_from };
        proof {
            before.label_host_step(id, next.model(), action, model_packet(sent), received_from);
            model_hosts_insert(self.hosts@, id, next);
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

    fn registered_keys(&self) -> (keys: Vec<u64>)
        ensures keys@.no_duplicates(),
            forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) == keys@.contains(id.value),
    {
        let mut keys = Vec::new();
        let iter = self.hosts.keys();
        let ghost all = iter.remaining().unref();
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert forall |i: int, j: int| 0 <= i < j < all.len()
                implies (#[trigger] all[i] != #[trigger] all[j]) by {
                assert(iter.remaining()[i] != iter.remaining()[j]);
            };
        }
        assert(all.no_duplicates());
        for key in scan: iter
            invariant keys@ == all.take(scan.index()),
                scan.seq().unref() == all,
                all.no_duplicates(),
        {
            proof {
                broadcast use vstd::seq::group_seq_axioms;
                assert(*key == all[scan.index()]);
                assert(all.take(scan.index() + 1) =~= keys@.push(*key));
            }
            keys.push(*key);
        }
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            broadcast use Set::lemma_map_by_contains;
            assert(keys@ =~= all);
            keys@.to_set_ensures();
        }
        keys
    }

    fn is_principal_after_failure(&self, keys: &Vec<u64>, removed: HostID, candidate: HostID) -> (ok: bool)
        requires forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) == keys@.contains(id.value),
        ensures
            ok ==> self.model().is_principal_excluding(candidate, removed),
            self.has_valid_registered_keys() ==> ok == self.model().is_principal_excluding(candidate, removed),
    {
        if candidate.value == removed.value || !super::is_live_host(&self.hosts, candidate) {
            return false;
        }
        let mut index = 0;
        while index < keys.len()
            invariant
                index <= keys@.len(),
                candidate != removed, self.model().is_member(candidate),
                forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) == keys@.contains(id.value),
                forall |i: int| 0 <= i < index ==> #[trigger]
                    self.model().list_does_not_skip(HostID { value: keys@[i] }, candidate, removed),
            decreases keys@.len() - index,
        {
            let key = keys[index];
            let id = HostID::new(key);
            if id.value != key {
                proof {
                    assert(keys@.contains(key));
                    assert(self.model().host_states.contains_key(HostID { value: key }));
                    if self.has_valid_registered_keys() {
                        HostID::from_in_range(key);
                    }
                }
                return false;
            }
            if id.value != removed.value {
                if let Some(host) = self.host(id) {
                    if host.is_live
                        && (between_exec(id, candidate, host.successors[0])
                            || between_exec(host.successors[0], candidate, host.successors[1])
                            || between_exec(host.successors[1], candidate, host.successors[2]))
                    {
                        assert(!self.model().list_does_not_skip(id, candidate, removed)) by {
                            broadcast use vstd::seq::group_seq_axioms;
                            let list = seq![id] + host.model().successors();
                            assert(list.len() == 4);
                            let skip = if between(id, candidate, host.model().successors()[0]) {
                                0int
                            } else if between(host.model().successors()[0], candidate, host.model().successors()[1]) {
                                1int
                            } else {
                                2int
                            };
                            assert(between(list[skip], candidate, list[skip + 1]));
                        };
                        return false;
                    }
                }
            }
            assert(self.model().list_does_not_skip(id, candidate, removed)) by {
                broadcast use vstd::seq::group_seq_axioms;
            };
            index += 1;
        }
        assert forall |id: HostID| self.model().is_member(id) && id != removed
            implies #[trigger] self.model().list_does_not_skip(id, candidate, removed) by {
            assert(keys@.contains(id.value));
        };
        true
    }

    fn has_surviving_successor(&self, id: HostID, removed: HostID) -> (ok: bool)
        ensures ok == self.model().has_live_successor_excluding(id, removed),
    {
        if id.value == removed.value {
            return true;
        }
        let host = match self.host(id) {
            Some(host) if host.is_live => host,
            _ => return true,
        };
        let mut index = 0;
        while index < R
            invariant
                index <= R,
                id != removed, self.model().is_member(id),
                host.model() == self.model().host_states.index(id),
                forall |i: int| 0 <= i < index ==> {
                    let successor = #[trigger] host.model().successors()[i];
                    successor == removed || !self.model().is_member(successor)
                },
            decreases R - index,
        {
            let successor = host.successors[index];
            if successor.value != removed.value && super::is_live_host(&self.hosts, successor) {
                proof {
                    broadcast use vstd::seq::group_seq_axioms;
                    assert(host.model().successors().contains(successor));
                    assert(self.model().is_member(successor));
                }
                return true;
            }
            index += 1;
        }
        proof {
            if self.model().has_live_successor_excluding(id, removed) {
                let successors = host.model().successors();
                let live = choose |s: HostID| #[trigger] successors.contains(s) && s != removed
                    && self.model().is_member(s);
                let i = successors.lemma_contains_to_index(live);
                assert(successors[i] == live);
            }
        }
        false
    }

    /// Tests both invariant clauses on the live members that would remain.
    /// A raw key outside the identifier space makes this scan reject the failure.
    fn failure_allowed(&self, removed: HostID) -> (ok: bool)
        ensures ok == (self.has_valid_registered_keys() && self.model().failure_guard(removed)),
    {
        let keys = self.registered_keys();
        let mut index = 0;
        let mut principal_count = 0;
        let ghost mut principals = Set::<HostID>::empty();
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            broadcast use vstd::set::group_set_lemmas;
        }
        while index < keys.len()
            invariant
                index <= keys@.len(), principal_count <= R + 1,
                keys@.no_duplicates(),
                forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) == keys@.contains(id.value),
                forall |i: int| 0 <= i < index ==> (HostID { value: #[trigger] keys@[i] }).well_formed(),
                principals.len() == principal_count,
                self.has_valid_registered_keys() && principal_count < R + 1 ==>
                    (forall |p: HostID| #[trigger] keys@.take(index as int).contains(p.value)
                        && self.model().is_principal_excluding(p, removed) ==> principals.contains(p)),
                forall |id: HostID| #[trigger] principals.contains(id)
                    ==> self.model().is_principal_excluding(id, removed)
                        && keys@.take(index as int).contains(id.value),
                forall |i: int| 0 <= i < index ==> #[trigger]
                    self.model().has_live_successor_excluding(HostID { value: keys@[i] }, removed),
            decreases keys@.len() - index,
        {
            let key = keys[index];
            let id = HostID::new(key);
            if id.value != key {
                proof {
                    assert(keys@.contains(key));
                    assert(self.model().host_states.contains_key(HostID { value: key }));
                    if self.has_valid_registered_keys() {
                        HostID::from_in_range(key);
                    }
                }
                return false;
            }
            proof { use_type_invariant(id); }
            if !self.has_surviving_successor(id, removed) {
                return false;
            }
            let ghost before = principals;
            let found = principal_count < R + 1 && self.is_principal_after_failure(&keys, removed, id);
            if found {
                proof {
                    broadcast use vstd::seq::group_seq_axioms;
                    broadcast use vstd::set::group_set_lemmas;
                    if keys@.take(index as int).contains(id.value) {
                        let earlier = keys@.take(index as int).lemma_contains_to_index(id.value);
                        assert(keys@[earlier] == keys@[index as int]);
                    }
                    assert(!principals.contains(id));
                    principals = principals.insert(id);
                }
                principal_count += 1;
            }
            proof {
                let prefix = keys@.take(index as int);
                let extended = keys@.take(index as int + 1);
                assert(extended =~= prefix.push(id.value));
                assert forall |p: HostID| #[trigger] principals.contains(p)
                    implies (self.model().is_principal_excluding(p, removed)
                        && extended.contains(p.value)) by {
                    if before.contains(p) {
                        assert(prefix.contains(p.value));
                    } else {
                        assert(p == id);
                        assert(extended[index as int] == p.value);
                        assert(extended.contains(p.value));
                        assert(self.model().is_principal_excluding(id, removed));
                    }
                };
                if self.has_valid_registered_keys() && principal_count < R + 1 {
                    assert forall |p: HostID| #[trigger] extended.contains(p.value)
                        && self.model().is_principal_excluding(p, removed)
                        implies principals.contains(p) by {
                        if p == id {
                            assert(found);
                        } else {
                            assert(prefix.contains(p.value));
                        }
                    };
                }
            }
            index += 1;
        }
        proof {
            assert forall |p: HostID| #[trigger] self.model().host_states.contains_key(p)
                implies p.well_formed() by {
                assert(keys@.contains(p.value));
                let i = keys@.lemma_contains_to_index(p.value);
                assert(keys@[i] == p.value);
            };
            assert forall |id: HostID| self.model().is_member(id) && id != removed
                implies #[trigger] self.model().has_live_successor_excluding(id, removed) by {
                assert(keys@.contains(id.value));
            };
            if principal_count < R + 1 && self.model().failure_guard(removed) {
                let witnesses = choose |w: Set<HostID>| w.len() >= R + 1
                    && (forall |p: HostID| #[trigger] w.contains(p)
                        ==> self.model().is_principal_excluding(p, removed));
                assert(keys@.take(index as int) =~= keys@);
                assert forall |p: HostID| #[trigger] witnesses.contains(p)
                    implies principals.contains(p) by {
                    assert(self.model().is_principal_excluding(p, removed));
                    assert(keys@.contains(p.value));
                };
                vstd::set_lib::lemma_len_subset(witnesses, principals);
            }
        }
        principal_count == R + 1
    }

    fn host(&self, id: HostID) -> (result: Option<&HostState>)
        ensures match result {
            Some(host) => self.model().host_states.contains_key(id)
                && host.model() == self.model().host_states.index(id),
            None => !self.model().host_states.contains_key(id),
        },
    {
        broadcast use Set::lemma_map_by_contains;
        self.hosts.get(&id.value)
    }
}

} // verus!
