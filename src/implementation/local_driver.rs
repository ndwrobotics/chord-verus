//! In-memory driver for the executable Chord hosts.
//!
//! The caller selects one event at a time. The shared host map supplies the
//! pre-state for joins and timeouts and lets the driver check failure guards.
//! Indexed packet delivery permits replay, reordering, and delayed snapshots.
//! The checked counters and caller-selected schedule give a finite trace
//! guarantee from bootstrap. Bounded maintenance and ring preservation
//! require separate evidence about a run.

use super::{
    routing::LookupStep, CounterExhausted, Delivery, DiscardReason, HostState, LookupStatus, Packet,
};
use crate::{
    hosts::R,
    ring::{between_exec, HostID},
    system::{SpecState, SystemAction},
};
use std::collections::HashMap;
use vstd::prelude::*;

mod routing;

#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
mod proofs;

#[cfg(verus_keep_ghost)]
pub(crate) mod progress;

#[cfg(verus_keep_ghost)]
use super::{
    driver_contract::{commits_host_action, records_network_action},
    refinement::{
        executes, executes_delivery, model_hosts, model_packet, refines_delivery, refines_step,
    },
};
#[cfg(verus_keep_ghost)]
use crate::{
    hosts::HostAction,
    ring::{between, M},
};
#[cfg(verus_keep_ghost)]
use proofs::{
    history_can_deliver, model_history, model_history_empty, model_history_push, model_hosts_insert,
};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

pub(crate) enum Event {
    Stabilize,
    Lookup { start: HostID, key: HostID },
    LookupTimeout { request_id: u64 },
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

/// Keeps a sent-packet history. Delivery by index permits delay, duplication, and reordering.
pub(crate) struct LocalDriver {
    hosts: HashMap<u64, HostState>,
    history: Vec<Packet>,
    actions: Ghost<Seq<SystemAction>>,
    call_hosts: Ghost<Seq<HostID>>,
    send_edges: Ghost<Seq<nat>>,
    snapshots: Ghost<Seq<SpecState>>,
}

impl LocalDriver {
    pub(crate) closed spec fn model(&self) -> SpecState {
        SpecState::from_parts(model_hosts(self.hosts@), model_history(self.history@))
    }

    /// Lookup uses the number of entries in the executable host map.
    pub(crate) closed spec fn host_count(&self) -> nat {
        self.hosts@.len()
    }

    pub(crate) closed spec fn sent_packets(&self) -> Seq<Packet> {
        self.history@
    }

    pub(crate) closed spec fn actions(&self) -> Seq<SystemAction> {
        self.actions@
    }

    /// One recorded call per edge, including ignored calls and errors.
    pub(crate) closed spec fn call_hosts(&self) -> Seq<HostID> {
        self.call_hosts@
    }

    pub(crate) closed spec fn send_origins(&self) -> Seq<nat> {
        self.send_edges@
    }

    pub(crate) closed spec fn snapshots(&self) -> Seq<SpecState> {
        self.snapshots@
    }

    /// Starts with four live positions in clockwise order and an empty packet history.
    pub(crate) fn bootstrap() -> (driver: Self)
        ensures
            driver.model().init(),
            driver.model().is_ideal(),
            driver.has_valid_registered_keys(),
            driver.actions().len() == 0,
            driver.valid_provenance(),
            driver.valid_trace(),
            driver.padded_protocol().trace(0).init(),
            driver.snapshots() == seq![driver.model()],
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
            driver.valid_trace(),
            driver.snapshots() == seq![driver.model()],
            driver.padded_protocol().trace(0).init() == driver.model().init(),
            driver.model() == SpecState::from_parts(model_hosts(hosts@), Set::empty()),
    {
        let ghost initial = SpecState::from_parts(model_hosts(hosts@), Set::empty());
        let ghost snapshots = seq![initial];
        let driver = Self {
            hosts,
            history: Vec::new(),
            actions: Ghost(Seq::empty()),
            call_hosts: Ghost(Seq::empty()),
            send_edges: Ghost(Seq::empty()),
            snapshots: Ghost(snapshots),
        };
        proof { model_history_empty(); }
        driver
    }

    /// Runs the read-only lookup against one borrowed ring snapshot.
    pub(crate) fn lookup(&self, start: HostID, key: HostID) -> (owner: Option<HostID>)
        requires self.model().is_ideal(),
        ensures
            owner.is_some() == self.model().is_member(start),
            owner.is_some() ==> self.model().is_key_owner(key, owner.unwrap()),
    {
        let ghost state = self.model();
        let ghost registered = self.hosts@.dom();
        proof {
            broadcast use Set::lemma_map_by_contains;
            assert forall |id: HostID| #[trigger] state.host_states.contains_key(id) implies
                registered.contains(id.value) by {};
        }
        let mut host = self.host(start)?;
        let mut lookup = host.start_lookup(start, key, self.hosts.len(), Ghost(state), Ghost(registered))?;
        loop
            invariant
                state == self.model(),
                state.is_ideal(),
                state.is_member(start),
                forall |id: HostID| #[trigger] state.is_member(id) ==> registered.contains(id.value),
                lookup.valid_for(state, registered),
                lookup.key == key,
                host.refine() == state.host_states.index(lookup.member),
            decreases lookup.remaining,
        {
            match host.advance_lookup(lookup, Ghost(state), Ghost(registered)) {
                LookupStep::Found(owner) => return Some(owner),
                LookupStep::Continue(next) => {
                    host = self.host(next.member)?;
                    lookup = next;
                },
                LookupStep::Incomplete => return None,
            }
        }
    }

    /// Reads the current protocol lookup status of a registered host.
    pub(crate) fn lookup_status(&self, id: HostID) -> (status: Option<LookupStatus>)
        ensures
            status.is_some() == self.model().host_states.contains_key(id),
            status matches Some(value) ==> value.model() == self.model().host_states.index(id).lookup,
    {
        Some(self.host(id)?.lookup)
    }

    pub(crate) fn step(&mut self, id: HostID, event: Event) -> (result: Result<Outcome, CounterExhausted>)
        requires old(self).valid_provenance(), old(self).valid_trace(),
        ensures
            final(self).valid_provenance(),
            final(self).valid_trace(),
            final(self).snapshots() == old(self).snapshots().push(final(self).model()),
            final(self).call_hosts() == old(self).call_hosts().push(id),
            final(self).padded_protocol().trace(0).init() == old(self).padded_protocol().trace(0).init(),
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
        let ghost previous = *self;
        let (result, Ghost(action)) = self.dispatch(id, event);
        let ghost edge = previous.actions().len();
        self.actions = Ghost(previous.actions().push(action));
        self.call_hosts = Ghost(previous.call_hosts().push(id));
        self.snapshots = Ghost(previous.snapshots().push(self.model()));
        if let Ok(Outcome::Applied { sent_index: Some(_) }) = result {
            self.send_edges = Ghost(previous.send_origins().push(edge));
        }
        proof { self.prove_step(&previous, action, result); }
        result
    }

    fn dispatch(&mut self, id: HostID, event: Event)
        -> (dispatch: (Result<Outcome, CounterExhausted>, Ghost<SystemAction>))
        requires old(self).valid_provenance(),
        ensures
            final(self).completes(old(self), id, event, dispatch.0),
            final(self).actions@ == old(self).actions@,
            final(self).call_hosts@ == old(self).call_hosts@,
            final(self).send_edges@ == old(self).send_edges@,
            final(self).snapshots@ == old(self).snapshots@,
            commits_host_action(old(self).model(), final(self).model(), dispatch.1@),
            records_network_action(old(self).model(), final(self).model(), dispatch.1@),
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
        let ghost states = model_hosts(self.hosts@);
        let ghost history = self.history@;
        if let Event::Register = event {
            if self.hosts.contains_key(&id.value) {
                return (Ok(Outcome::Ignored), Ghost(SystemAction::Stutter));
            }
            let next = HostState::inactive(id);
            proof {
                broadcast use Set::lemma_map_by_contains;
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
            assert(states.index(id) == host.refine());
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
            Event::Lookup { start, key } => {
                let limit = self.hosts.len();
                proof { action = HostAction::StartLookup { start, key, limit: limit as nat }; }
                let result = host.begin_lookup(start, key, limit);
                assert(refines_step(result, *host, states, action));
                result
            },
            Event::LookupTimeout { request_id } => {
                proof { action = HostAction::LookupTimeout { request_id: request_id as nat }; }
                let result = host.lookup_timeout(request_id);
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
                assert(refines_delivery(delivery, *host, states, packet.model()));
                assert(executes_delivery(delivery, host.refine(), packet.model()));
                match delivery {
                    Ok(Delivery::Handled(next, sent)) => {
                        assert(refines_step(Ok(Some((next, sent))), *host, states, action));
                        Ok(Some((next, sent)))
                    },
                    Ok(Delivery::Ignored) => Ok(None),
                    Ok(Delivery::Discarded(reason)) => {
                        let ghost discard = reason.model(packet.model());
                        proof {
                            assert(host.refine().step_with_action(&host.refine(), states, discard, None));
                            assert(states.insert(id, host.refine()) =~= states);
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
            assert(next.refine().step_with_action(&host.refine(), states, action, model_packet(sent)));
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
                            let list = seq![id] + host.refine().successors();
                            assert(list.len() == 4);
                            let skip = if between(id, candidate, host.refine().successors()[0]) {
                                0int
                            } else if between(host.refine().successors()[0], candidate, host.refine().successors()[1]) {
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
                host.refine() == self.model().host_states.index(id),
                forall |i: int| 0 <= i < index ==> {
                    let successor = #[trigger] host.refine().successors()[i];
                    successor == removed || !self.model().is_member(successor)
                },
            decreases R - index,
        {
            let successor = host.successors[index];
            if successor.value != removed.value && super::is_live_host(&self.hosts, successor) {
                proof {
                    broadcast use vstd::seq::group_seq_axioms;
                    assert(host.refine().successors().contains(successor));
                    assert(self.model().is_member(successor));
                }
                return true;
            }
            index += 1;
        }
        proof {
            if self.model().has_live_successor_excluding(id, removed) {
                let successors = host.refine().successors();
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
            assert(keys@.take(index as int) =~= keys@);
            self.prove_failure_scan(removed, keys@, principals);
        }
        principal_count == R + 1
    }

    fn host(&self, id: HostID) -> (result: Option<&HostState>)
        ensures match result {
            Some(host) => self.model().host_states.contains_key(id)
                && host.refine() == self.model().host_states.index(id),
            None => !self.model().host_states.contains_key(id),
        },
    {
        broadcast use Set::lemma_map_by_contains;
        self.hosts.get(&id.value)
    }
}

} // verus!
