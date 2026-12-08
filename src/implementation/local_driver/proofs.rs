//! Specifications and proofs for the in-memory driver.

use super::{Event, LocalDriver, Outcome};
use crate::{
    hosts::{self, HostAction, R},
    implementation::{
        driver_contract::{commits_host_action, records_network_action, refine_driver_step},
        refinement::{
            discard_reason, local_failure, model_hosts, packet_transition, timer_transition,
        },
        CounterExhausted, DiscardReason, HostState, Packet,
    },
    ring::HostID,
    system::{SpecExecution, SpecState, SystemAction},
};
use vstd::prelude::*;

verus! {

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
                        Self::Lookup { start, key } => received_from.is_none()
                            && (action matches HostAction::StartLookup { start: from, key: target, .. }
                                && from == start && target == key),
                        Self::LookupTimeout { request_id } => received_from.is_none()
                            && action == (HostAction::LookupTimeout { request_id: request_id as nat }),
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

impl LocalDriver {
    pub(crate) open spec fn valid_trace(&self) -> bool {
        let execution = self.padded_protocol();
        self.snapshots().len() == self.actions().len() + 1
            && self.snapshots()[self.actions().len() as int] == self.model()
            && self.call_hosts().len() == self.actions().len()
            && forall |t: nat| t < self.actions().len() ==> #[trigger] execution.valid_step_at(t)
    }

    /// `bootstrap` supplies the initial-state premise and `step` preserves it.
    pub(crate) proof fn refine_trace(&self)
        requires self.valid_trace(), self.padded_protocol().trace(0).init(),
        ensures self.padded_protocol().valid_prefix(self.actions().len()),
    {
    }

    /// A total projection for reuse of trace theorems. All edges past the
    /// recorded prefix are stutters at the final executable snapshot.
    pub(crate) open spec fn padded_protocol(&self) -> SpecExecution {
        let snapshots = self.snapshots();
        let actions = self.actions();
        let end = actions.len();
        SpecExecution::from_parts(
            |t: nat| if t <= end { snapshots[t as int] } else { self.model() },
            |t: nat| if t < end { actions[t as int] } else { SystemAction::Stutter },
        )
    }

    pub(crate) open spec fn trace_preserves_ring(&self) -> bool {
        let execution = self.padded_protocol();
        (forall |t: nat| t < self.actions().len() ==> #[trigger] execution.join_preserves_at(t))
            && (forall |t: nat| t < self.actions().len() ==> execution.trace(t + 1)
                .list_changing_reply_is_current(execution.trace(t), #[trigger] (execution.actions)(t)))
    }

    /// Every recorded snapshot satisfies Zave's invariant and its six corollaries
    /// if joins preserve the invariant and list-changing replies are current.
    pub(crate) proof fn refine_with_invariant(&self) -> (execution: SpecExecution)
        requires
            self.valid_trace(), self.padded_protocol().trace(0).init(), self.trace_preserves_ring(),
        ensures
            execution == self.padded_protocol(),
            execution.is_valid(), execution.invariant_preservation_assumptions(),
            forall |t: nat| t <= self.actions().len() ==> ({
                let state = #[trigger] execution.trace(t);
                state == self.snapshots()[t as int] && state.has_ring_safety()
            }),
    {
        let execution = self.refine_padded_trace();
        self.padded_trace_preserves_ring(execution);
        let end = self.actions().len();
        assert forall |t: nat| t <= end implies ({
            let state = #[trigger] execution.trace(t);
            state == self.snapshots()[t as int] && state.has_ring_safety()
        }) by {
            execution.ring_safety_holds_at(t);
        };
        execution
    }

    /// The finite projection is still a valid execution after padding with stutters.
    proof fn refine_padded_trace(&self) -> (execution: SpecExecution)
        requires self.valid_trace(), self.padded_protocol().trace(0).init(),
        ensures execution == self.padded_protocol(), execution.is_valid(),
    {
        self.refine_trace();
        let execution = self.padded_protocol();
        let end = self.actions().len();
        assert(execution.trace(end) == self.model());
        assert forall |t: nat| #[trigger] execution.valid_step_at(t) by {
            if end <= t {
                self.model().label_stutter();
            }
        };
        execution
    }

    /// Padding adds no joins or list-changing replies.
    proof fn padded_trace_preserves_ring(&self, execution: SpecExecution)
        requires
            self.valid_trace(), self.trace_preserves_ring(),
            execution == self.padded_protocol(), execution.is_valid(),
        ensures execution.invariant_preservation_assumptions(),
    {
        let end = self.actions().len();
        assert(execution.trace(end) == self.model());
        assert(execution.list_changing_replies_are_current());
        assert forall |t: nat| #[trigger] execution.join_preserves_at(t) by {
            if end <= t {
                assert(execution.trace(t) == execution.trace(t + 1));
                assert(!execution.is_join(t));
            }
        };
        execution.establish_preservation();
    }

    pub(crate) open spec fn valid_provenance(&self) -> bool {
        self.send_origins().len() == self.sent_packets().len()
            && forall |index: int| 0 <= index < self.sent_packets().len() ==> {
                let edge = #[trigger] self.send_origins()[index];
                edge < self.actions().len()
                    && self.actions()[edge as int].sent_packet() == Some(self.sent_packets()[index].model())
            }
            && forall |earlier: int, later: int|
                #![trigger self.send_origins()[earlier], self.send_origins()[later]]
                0 <= earlier < later < self.send_origins().len()
                    ==> self.send_origins()[earlier] < self.send_origins()[later]
    }

    /// Appending the new event preserves the earlier edges and extends packet provenance.
    pub(super) proof fn prove_step(
        &self, previous: &Self, action: SystemAction, result: Result<Outcome, CounterExhausted>,
    )
        requires
            previous.valid_trace(),
            previous.valid_provenance(),
            self.actions() == previous.actions().push(action),
            self.call_hosts().len() == self.actions().len(),
            self.snapshots() == previous.snapshots().push(self.model()),
            commits_host_action(previous.model(), self.model(), action),
            records_network_action(previous.model(), self.model(), action),
            action.has_valid_origin(previous.actions().len(), |t: nat| previous.actions()[t as int]),
            match result {
                Ok(Outcome::Applied { sent_index: Some(index) }) =>
                    index == previous.sent_packets().len()
                        && self.sent_packets().len() == index + 1
                        && self.sent_packets().take(index as int) == previous.sent_packets()
                        && action.sent_packet() == Some(self.sent_packets()[index as int].model())
                        && self.send_origins() == previous.send_origins().push(previous.actions().len()),
                _ => self.sent_packets() == previous.sent_packets()
                    && self.send_origins() == previous.send_origins()
                    && action.sent_packet().is_none(),
            },
        ensures
            self.valid_trace(),
            self.valid_provenance(),
            self.model().next(previous.model()),
            self.model().next_with_action(previous.model(), action),
    {
        let history = previous.sent_packets();
        let actions = previous.actions();
        let send_edges = previous.send_origins();
        let previous_execution = previous.padded_protocol();
        let edge = actions.len();
        refine_driver_step(previous.model(), self.model(), action);
        let execution = self.padded_protocol();
        assert forall |t: nat| t < self.actions().len() implies #[trigger] execution.valid_step_at(t) by {
            let label = (execution.actions)(t);
            if t < edge {
                assert(previous_execution.valid_step_at(t));
                assert(execution.trace(t) == previous_execution.trace(t));
                assert(execution.trace(t + 1) == previous_execution.trace(t + 1));
                assert(label == (previous_execution.actions)(t));
            } else {
                assert(t == edge);
                assert(execution.trace(t) == previous.model());
                assert(execution.trace(t + 1) == self.model());
                assert(label == action);
            }
            if let SystemAction::Host { received_from: Some(origin), .. } = label {
                assert(origin < t);
                assert((execution.actions)(origin) == actions[origin as int]);
            }
        };
        assert forall |index: int| 0 <= index < self.sent_packets().len() implies ({
            let origin = #[trigger] self.send_origins()[index];
            origin < self.actions().len()
                && self.actions()[origin as int].sent_packet() == Some(self.sent_packets()[index].model())
        }) by {
            if index < history.len() {
                assert(send_edges[index] < actions.len());
            }
        }
        assert forall |earlier: int, later: int|
            #![trigger self.send_origins()[earlier], self.send_origins()[later]]
            0 <= earlier < later < self.send_origins().len()
            implies self.send_origins()[earlier] < self.send_origins()[later] by {
            if later < send_edges.len() {
                assert(send_edges[earlier] < send_edges[later]);
            } else {
                assert(send_edges[earlier] < actions.len());
            }
        }
    }

    /// The completed scan decides both parts of the system failure guard.
    pub(super) proof fn prove_failure_scan(&self, removed: HostID, keys: Seq<u64>, principals: Set<HostID>)
        requires
            principals.len() <= R + 1,
            forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) == keys.contains(id.value),
            forall |i: int| 0 <= i < keys.len() ==> (HostID { value: #[trigger] keys[i] }).well_formed(),
            forall |i: int| 0 <= i < keys.len() ==>
                #[trigger] self.model().has_live_successor_excluding(HostID { value: keys[i] }, removed),
            forall |id: HostID| #[trigger] principals.contains(id) ==> self.model().is_principal_excluding(id, removed),
            self.has_valid_registered_keys() && principals.len() < R + 1 ==>
                (forall |id: HostID| #[trigger] keys.contains(id.value)
                    && self.model().is_principal_excluding(id, removed) ==> principals.contains(id)),
        ensures
            self.has_valid_registered_keys(),
            self.model().failure_guard(removed) == (principals.len() == R + 1),
    {
        assert forall |p: HostID| #[trigger] self.model().host_states.contains_key(p)
            implies p.well_formed() by {
            assert(keys.contains(p.value));
            let i = keys.lemma_contains_to_index(p.value);
            assert(keys[i] == p.value);
        };
        assert forall |id: HostID| self.model().is_member(id) && id != removed
            implies #[trigger] self.model().has_live_successor_excluding(id, removed) by {
            assert(keys.contains(id.value));
        };
        if principals.len() < R + 1 && self.model().failure_guard(removed) {
            let witnesses = choose |w: Set<HostID>| w.len() >= R + 1
                && (forall |p: HostID| #[trigger] w.contains(p)
                    ==> self.model().is_principal_excluding(p, removed));
            assert forall |p: HostID| #[trigger] witnesses.contains(p)
                implies principals.contains(p) by {
                assert(self.model().is_principal_excluding(p, removed));
                assert(keys.contains(p.value));
            };
            vstd::set_lib::lemma_len_subset(witnesses, principals);
        }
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
                Event::Lookup { start, key } => host.begin_lookup(start, key, self.host_count()),
                Event::LookupTimeout { request_id } => host.lookup_timeout(request_id as nat),
                Event::Timeout { request_id } => timer_transition(host, states, request_id),
                Event::Deliver { sent_index } if sent_index < self.sent_packets().len() =>
                    packet_transition(host, self.sent_packets()[sent_index as int].model()),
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
                Some((next, _)) if !(event is Fail)
                    && (next.next_request_id > u64::MAX || next.next_lookup_id > u64::MAX) => result is Err,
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

}

pub(super) proof fn model_hosts_insert(states: Map<u64, HostState>, id: HostID, host: HostState)
    ensures model_hosts(states.insert(id.value, host)) == model_hosts(states).insert(id, host.refine()),
{
    broadcast use Set::lemma_map_by_contains;
    assert(model_hosts(states.insert(id.value, host)) =~= model_hosts(states).insert(id, host.refine()));
}

pub(super) open spec fn model_history(history: Seq<Packet>) -> Set<hosts::Packet> {
    history.map_values(|packet: Packet| packet.model()).to_set()
}

pub(super) proof fn model_history_empty()
    ensures model_history(Seq::empty()) == Set::<hosts::Packet>::empty(),
{
    let projected = Seq::<Packet>::empty().map_values(|packet: Packet| packet.model());
    projected.to_set_ensures();
    assert(projected.to_set() =~= Set::empty());
}

pub(super) proof fn history_can_deliver(history: Seq<Packet>, index: int)
    requires 0 <= index < history.len(),
    ensures model_history(history).contains(history[index].model()),
{
    let projected = history.map_values(|packet: Packet| packet.model());
    assert(projected[index] == history[index].model());
    projected.to_set_ensures();
}

pub(super) proof fn model_history_push(history: Seq<Packet>, packet: Packet)
    ensures model_history(history.push(packet)) == model_history(history).insert(packet.model()),
{
    let projected = history.map_values(|p: Packet| p.model());
    assert(history.push(packet).map_values(|p: Packet| p.model()) =~= projected.push(packet.model()));
    projected.lemma_push_to_set_commute(packet.model());
}

} // verus!
