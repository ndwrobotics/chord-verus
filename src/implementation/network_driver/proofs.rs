//! Local executable-call correspondence and the scheduled refinement proof.

use super::NetworkDriver;
use crate::{
    hosts,
    implementation::{
        driver_contract::{commits_host_action, records_network_action, DriverSnapshot},
        network_driver::{host_steps::bootstrap_host, local_trace::NodeStep, BOOTSTRAP_NODES},
        network_node::NetworkNode,
        refinement::model_packet,
        HostState,
    },
    ring::HostID,
    system::SystemAction,
};
use vstd::prelude::*;

verus! {

/// Observations of the deployed event loops, indexed by the proof's schedule.
/// These mathematical functions do not require a runtime log.
pub(crate) ghost struct NodeCalls {
    pub nodes_at: spec_fn(nat) -> Map<u64, NetworkNode>,
    pub receipts: spec_fn(nat) -> Option<NodeStep>,
}

impl NodeCalls {
    pub(crate) open spec fn starts_from(self, driver: NetworkDriver) -> bool {
        self.matches_snapshot(driver, 0)
    }

    /// This is the postcondition of one `NetworkNode::step` call on the
    /// scheduled node. Every other node stays at its current local state.
    pub(crate) open spec fn runs_once_at(self, driver: NetworkDriver, t: nat) -> bool {
        let id = (driver.schedule())(t).value;
        let before = (self.nodes_at)(t);
        let after = (self.nodes_at)(t + 1);
        &&& before.contains_key(id)
        &&& after == before.insert(id, after.index(id))
        &&& after.index(id).records_step(&before.index(id), (self.receipts)(t))
    }

    pub(crate) open spec fn matches_snapshot(self, driver: NetworkDriver, t: nat) -> bool {
        let nodes = (self.nodes_at)(t);
        forall |id: u64| nodes.contains_key(id) ==> {
            let node = #[trigger] nodes.index(id);
            node.host_state().model().id().value == id
                && driver.matches_node(self.receipts, t, &node)
        }
    }

    /// The transport supplies this correspondence for actual dispatched frames.
    pub(crate) open spec fn tcp_dispatches_have_origins(self) -> bool {
        forall |t: nat| (#[trigger] (self.receipts)(t)) matches Some(step)
            && step.observation.received_from.is_some()
            ==> exists |edge: nat| #[trigger] self.is_send_origin(t, edge)
    }

    pub(crate) open spec fn is_send_origin(self, t: nat, edge: nat) -> bool {
        same_send((self.receipts)(t), (self.receipts)(edge), t, edge)
    }
}

pub(crate) open spec fn same_send(
    dispatch: Option<NodeStep>, emission: Option<NodeStep>, t: nat, edge: nat,
) -> bool {
    &&& edge < t
    &&& dispatch matches Some(receive)
    &&& emission matches Some(send)
    &&& receive.observation.received_from == Some(send.position)
    &&& send.observation.sent.is_some()
    &&& receive.observation.action matches Some(action)
    &&& action.received_packet() == model_packet(send.observation.sent)
}

/// A snapshot together with the local event counts and the receipt that led to it.
pub(super) ghost struct ScheduledStep {
    pub(super) snapshot: DriverSnapshot,
    pub(super) counts: Map<u64, nat>,
    pub(super) receipt: Option<NodeStep>,
}

impl ScheduledStep {
    pub(super) open spec fn bootstrap(hosts: Map<u64, HostState>) -> Self {
        Self {
            snapshot: DriverSnapshot { hosts, sent_packets: Set::empty() },
            counts: Map::empty(),
            receipt: None,
        }
    }

    pub(super) open spec fn count(self, host: u64) -> nat {
        if self.counts.contains_key(host) { self.counts.index(host) } else { 0nat }
    }

    pub(super) open spec fn accepts(self, host: HostID, step: NodeStep) -> bool {
        &&& self.snapshot.hosts.contains_key(host.value)
        &&& self.snapshot.hosts.index(host.value) == step.before
        &&& step.position.host == host.value
        &&& step.position.event == self.count(host.value)
        &&& step.valid()
    }

    /// A call with no receipt stutters. A proposed receipt outside the
    /// step contract is also modeled as a stutter. Actual selected calls are
    /// proved to pass the check by `NetworkDriver::record_call`.
    pub(super) open spec fn advance(self, host: HostID, receipt: Option<NodeStep>) -> Self {
        match receipt {
            Some(step) if self.accepts(host, step) => Self {
                snapshot: DriverSnapshot {
                    hosts: self.snapshot.hosts.insert(host.value, step.after),
                    sent_packets: match model_packet(step.observation.sent) {
                        Some(packet) => self.snapshot.sent_packets.insert(packet),
                        None => self.snapshot.sent_packets,
                    },
                },
                counts: self.counts.insert(host.value, self.count(host.value) + 1),
                receipt,
            },
            _ => Self { receipt: None, ..self },
        }
    }
}

impl NetworkDriver {
    pub(crate) closed spec fn initial_is_bootstrap(self) -> bool {
        let members = self.members@;
        &&& members[0].value < members[1].value < members[2].value < members[3].value
        &&& self.initial.dom() == set![members[0].value, members[1].value, members[2].value, members[3].value]
        &&& forall |i: int| 0 <= i < BOOTSTRAP_NODES ==>
            bootstrap_host((#[trigger] self.initial.index(members[i].value)).model(), members, i as nat)
    }

    pub(super) proof fn prove_bootstrap(
        nodes: [&NetworkNode; BOOTSTRAP_NODES], scheduler: spec_fn(nat) -> HostID,
    ) -> (driver: Self)
        requires forall |i: int| 0 <= i < BOOTSTRAP_NODES ==> {
            let node = #[trigger] nodes@[i];
            node.has_verified_state() && node.step_count() == 0
                && node.bootstrap_members() == nodes@[0].bootstrap_members()
                && node.bootstrap_index() == i
        },
        ensures
            driver.initial_is_bootstrap(),
            driver.schedule() == scheduler,
            forall |receipts: spec_fn(nat) -> Option<NodeStep>, i: int| 0 <= i < BOOTSTRAP_NODES
                ==> #[trigger] driver.matches_node(receipts, 0, nodes@[i]),
    {
        broadcast use vstd::map::group_map_lemmas;
        let members = nodes@[0].bootstrap_members();
        let ids = members@;
        nodes@[0].initial_host_facts();
        let driver = Self {
            members,
            initial: map![
                ids[0].value => nodes@[0].host_state(),
                ids[1].value => nodes@[1].host_state(),
                ids[2].value => nodes@[2].host_state(),
                ids[3].value => nodes@[3].host_state(),
            ],
            scheduler,
        };
        assert forall |receipts: spec_fn(nat) -> Option<NodeStep>, i: int| 0 <= i < BOOTSTRAP_NODES
            implies #[trigger] driver.matches_node(receipts, 0, nodes@[i]) by {
            nodes@[i].initial_host_facts();
            assert(driver.step_at(receipts, 0) == ScheduledStep::bootstrap(driver.initial));
        };
        assert forall |i: int| 0 <= i < BOOTSTRAP_NODES implies
            bootstrap_host((#[trigger] driver.initial.index(ids[i].value)).model(), ids, i as nat) by {
            nodes@[i].initial_host_facts();
        };
        driver
    }

    /// The executable node is at this snapshot and local event count.
    pub(crate) closed spec fn matches_node(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, n: nat, node: &NetworkNode,
    ) -> bool {
        let id = node.host_state().model().id().value;
        let current = self.step_at(receipts, n);
        &&& node.has_verified_state()
        &&& node.bootstrap_members() == self.members
        &&& node.bootstrap_index() < BOOTSTRAP_NODES
        &&& self.members@[node.bootstrap_index() as int].value == id
        &&& current.snapshot.hosts.contains_key(id)
        &&& current.snapshot.hosts.index(id) == node.host_state()
        &&& current.count(id) == node.step_count()
    }

    pub(super) proof fn matched_node_is_verified(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, n: nat, node: &NetworkNode,
    )
        requires self.matches_node(receipts, n, node),
        ensures node.has_verified_state(),
    {
    }

    /// Associate the receipt returned by an actual call with its scheduled edge.
    pub(crate) open spec fn with_call(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, t: nat, receipt: Option<NodeStep>,
    ) -> spec_fn(nat) -> Option<NodeStep> {
        |edge: nat| if edge == t { receipt } else { receipts(edge) }
    }

    pub(crate) open spec fn records_call(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, t: nat,
        before: &NetworkNode, after: &NetworkNode, receipt: Option<NodeStep>,
    ) -> bool {
        let observed = self.with_call(receipts, t, receipt);
        &&& after.records_step(before, receipt)
        &&& self.uses_call(observed, t, after)
        &&& forall |other: &NetworkNode| #[trigger] self.matches_node(receipts, t, other)
            && other.host_state().model().id() != (self.schedule())(t)
            ==> self.matches_node(observed, t + 1, other)
    }

    pub(crate) open spec fn uses_call(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, t: nat, after: &NetworkNode,
    ) -> bool {
        &&& self.receipt_at(receipts, t) == receipts(t)
        &&& self.matches_node(receipts, t + 1, after)
        &&& forall |other: &NetworkNode| #[trigger] self.matches_node(receipts, t, other)
            && other.host_state().model().id() != (self.schedule())(t)
            ==> self.matches_node(receipts, t + 1, other)
    }

    /// For independently running nodes, use the same contract directly on the
    /// states and receipt of their actual `step` call.
    pub(crate) proof fn record_call(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, t: nat,
        before: &NetworkNode, after: &NetworkNode, receipt: Option<NodeStep>,
    )
        requires
            self.matches_node(receipts, t, before),
            (self.schedule())(t) == before.host_state().model().id(),
            after.records_step(before, receipt),
        ensures self.records_call(receipts, t, before, after, receipt),
    {
        let observed = self.with_call(receipts, t, receipt);
        self.later_call_preserves_state(receipts, t, receipt, t);
        self.prove_call(observed, t, before, after);
        assert forall |other: &NetworkNode| #[trigger] self.matches_node(receipts, t, other)
            && other.host_state().model().id() != (self.schedule())(t)
            implies self.matches_node(observed, t + 1, other) by {
            assert(self.matches_node(observed, t, other));
        };
    }

    proof fn prove_call(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, t: nat,
        before: &NetworkNode, after: &NetworkNode,
    )
        requires
            self.matches_node(receipts, t, before),
            (self.schedule())(t) == before.host_state().model().id(),
            after.records_step(before, receipts(t)),
        ensures
            self.uses_call(receipts, t, after),
            after.host_state().model().id() == before.host_state().model().id(),
    {
        broadcast use vstd::map::group_map_lemmas;
        let receipt = receipts(t);
        after.step_facts(before, receipt);
        let id = (self.scheduler)(t);
        let previous = self.step_at(receipts, t);
        let next = self.step_at(receipts, t + 1);
        assert(next == previous.advance(id, receipt));
        if let Some(step) = receipt {
            assert(previous.accepts(id, step));
        }
        assert forall |other: &NetworkNode| #[trigger] self.matches_node(receipts, t, other)
            && other.host_state().model().id() != id
            implies self.matches_node(receipts, t + 1, other) by {
            let other_id = other.host_state().model().id().value;
            assert(other_id != id.value);
        };
    }

    pub(super) proof fn prove_call_correspondence(self, calls: NodeCalls)
        requires
            calls.starts_from(self),
            forall |t: nat| #[trigger] calls.runs_once_at(self, t),
            calls.tcp_dispatches_have_origins(),
        ensures
            forall |n: nat| #[trigger] calls.matches_snapshot(self, n),
            forall |t: nat| #[trigger] self.receipt_at(calls.receipts, t) == (calls.receipts)(t),
            self.tcp_dispatches_have_origins(calls.receipts),
    {
        assert forall |n: nat| #[trigger] calls.matches_snapshot(self, n) by {
            self.prove_snapshot_matches_calls(calls, n);
        };
        assert forall |t: nat| #[trigger] self.receipt_at(calls.receipts, t) == (calls.receipts)(t) by {
            self.prove_snapshot_matches_calls(calls, t + 1);
        };
        assert forall |t: nat| (#[trigger] self.receipt_at(calls.receipts, t)) matches Some(step)
            && step.observation.received_from.is_some()
            implies (exists |edge: nat| #[trigger] self.is_send_origin(calls.receipts, t, edge)) by {
            assert(self.receipt_at(calls.receipts, t) == (calls.receipts)(t));
            assert(exists |edge: nat| #[trigger] calls.is_send_origin(t, edge));
            let edge = choose |edge: nat| #[trigger] calls.is_send_origin(t, edge);
            assert(self.receipt_at(calls.receipts, edge) == (calls.receipts)(edge));
            assert(self.is_send_origin(calls.receipts, t, edge));
        };
    }

    proof fn prove_snapshot_matches_calls(self, calls: NodeCalls, n: nat)
        requires calls.starts_from(self), forall |t: nat| #[trigger] calls.runs_once_at(self, t),
        ensures
            calls.matches_snapshot(self, n),
            n > 0 ==> self.receipt_at(calls.receipts, (n - 1) as nat) == (calls.receipts)((n - 1) as nat),
        decreases n,
    {
        broadcast use vstd::map::group_map_lemmas;
        if n > 0 {
            let t = (n - 1) as nat;
            self.prove_snapshot_matches_calls(calls, t);
            assert(calls.runs_once_at(self, t));
            let id = (self.scheduler)(t).value;
            let before = (calls.nodes_at)(t);
            let after = (calls.nodes_at)(n);
            self.prove_call(calls.receipts, t, &before.index(id), &after.index(id));
            assert forall |other: u64| after.contains_key(other) implies ({
                let node = #[trigger] after.index(other);
                node.host_state().model().id().value == other
                    && self.matches_node(calls.receipts, n, &node)
            }) by {
                if other != id {
                    assert(before.index(other) == after.index(other));
                    assert(self.matches_node(calls.receipts, t, &before.index(other)));
                }
            };
        }
    }

    proof fn later_call_preserves_state(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, edge: nat, receipt: Option<NodeStep>, n: nat,
    )
        requires n <= edge,
        ensures self.step_at(self.with_call(receipts, edge, receipt), n) == self.step_at(receipts, n),
        decreases n,
    {
        if n > 0 {
            self.later_call_preserves_state(receipts, edge, receipt, (n - 1) as nat);
        }
    }

    /// The trusted TCP boundary supplies the exact earlier send for a dispatch.
    pub(crate) open spec fn tcp_dispatches_have_origins(
        self, receipts: spec_fn(nat) -> Option<NodeStep>,
    ) -> bool {
        forall |t: nat| (#[trigger] self.receipt_at(receipts, t)) matches Some(step)
            && step.observation.received_from.is_some()
            ==> exists |edge: nat| #[trigger] self.is_send_origin(receipts, t, edge)
    }

    pub(crate) open spec fn is_send_origin(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, t: nat, edge: nat,
    ) -> bool {
        same_send(self.receipt_at(receipts, t), self.receipt_at(receipts, edge), t, edge)
    }

    pub(super) proof fn prove_driver_conditions(self, receipts: spec_fn(nat) -> Option<NodeStep>)
        requires self.initial_is_bootstrap(), self.tcp_dispatches_have_origins(receipts),
        ensures
            self.execution(receipts).starts_from_bootstrap(),
            forall |t: nat| #[trigger] self.execution(receipts).conforms_at(t),
            forall |t: nat, edge: nat| #[trigger] self.is_send_origin(receipts, t, edge)
                ==> (self.action_at(receipts, t) matches SystemAction::Host { received_from: Some(origin), .. }
                    && origin == edge),
    {
        self.prove_initialization(receipts);
        assert forall |t: nat| #[trigger] self.execution(receipts).conforms_at(t) by {
            self.prove_step(receipts, t);
        };
        assert forall |t: nat, edge: nat| #[trigger] self.is_send_origin(receipts, t, edge)
            implies (self.action_at(receipts, t) matches SystemAction::Host { received_from: Some(origin), .. }
                && origin == edge) by {
            let chosen = choose |origin: nat| #[trigger] self.is_send_origin(receipts, t, origin);
            self.origin_is_unique(receipts, t, edge, chosen);
        };
    }

    proof fn prove_initialization(self, receipts: spec_fn(nat) -> Option<NodeStep>)
        requires self.initial_is_bootstrap(),
        ensures self.execution(receipts).starts_from_bootstrap(),
    {
        broadcast use Set::lemma_map_by_contains;
        let members = self.members@;
        let state = self.snapshot_at(receipts, 0).model();
        let (a, b, c, d) = (members[0], members[1], members[2], members[3]);
        assert(state.host_states.dom() =~= set![a, b, c, d]);
        assert(bootstrap_host(self.initial.index(a.value).model(), members, 0));
        assert(bootstrap_host(self.initial.index(b.value).model(), members, 1));
        assert(bootstrap_host(self.initial.index(c.value).model(), members, 2));
        assert(bootstrap_host(self.initial.index(d.value).model(), members, 3));
        state.init_four_node_ring(a, b, c, d);
    }

    proof fn prove_step(self, receipts: spec_fn(nat) -> Option<NodeStep>, t: nat)
        requires self.tcp_dispatches_have_origins(receipts),
        ensures self.execution(receipts).conforms_at(t),
    {
        broadcast use Set::lemma_map_by_contains;
        broadcast use vstd::map::group_map_lemmas;
        let before = self.snapshot_at(receipts, t).model();
        let after = self.snapshot_at(receipts, t + 1).model();
        let label = self.action_at(receipts, t);
        let id = (self.scheduler)(t);
        if let Some(step) = self.receipt_at(receipts, t) {
            assert(self.step_at(receipts, t).accepts(id, step));
            assert(after.host_states =~= before.host_states.insert(id, step.after.model()));
            if let Some(action) = step.observation.action {
                assert(step.after.model().step_with_action(
                    &before.host_states.index(id), before.host_states, action, model_packet(step.observation.sent),
                ));
            } else {
                assert(after.host_states =~= before.host_states);
            }
        }
        assert(commits_host_action(before, after, label));

        if let SystemAction::Host { action, received_from: Some(edge), .. } = label {
            assert(self.is_send_origin(receipts, t, edge));
            let packet = action.received_packet().unwrap();
            assert(self.action_at(receipts, edge).sent_packet() == Some(packet));
            self.earlier_send_recorded(receipts, edge, t, packet);
        }
        assert(records_network_action(before, after, label));
    }

    proof fn earlier_send_recorded(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, edge: nat, t: nat, packet: hosts::Packet,
    )
        requires edge < t, self.action_at(receipts, edge).sent_packet() == Some(packet),
        ensures self.snapshot_at(receipts, t).sent_packets.contains(packet),
        decreases t,
    {
        let last = (t - 1) as nat;
        if edge < last {
            self.earlier_send_recorded(receipts, edge, last, packet);
        } else {
            assert(edge == last);
        }
    }

    proof fn count_monotone(self, receipts: spec_fn(nat) -> Option<NodeStep>, from: nat, to: nat, id: u64)
        requires from <= to,
        ensures self.step_at(receipts, from).count(id) <= self.step_at(receipts, to).count(id),
        decreases to - from,
    {
        broadcast use vstd::map::group_map_lemmas;
        if from < to {
            self.count_monotone(receipts, from, (to - 1) as nat, id);
        }
    }

    /// The same sender and local event index identify a unique global edge.
    proof fn origin_is_unique(self, receipts: spec_fn(nat) -> Option<NodeStep>, t: nat, first: nat, second: nat)
        requires self.is_send_origin(receipts, t, first), self.is_send_origin(receipts, t, second),
        ensures first == second,
    {
        broadcast use vstd::map::group_map_lemmas;
        let sender = self.receipt_at(receipts, first).unwrap().position.host;
        if first < second {
            self.count_monotone(receipts, first + 1, second, sender);
        } else if second < first {
            self.count_monotone(receipts, second + 1, first, sender);
        }
    }
}

} // verus!
