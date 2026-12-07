//! The scheduled calls of the TCP implementation, indexed by global edge.

#[cfg(verus_keep_ghost)]
#[path = "proofs.rs"]
mod proofs;

use super::{local_trace::NodeStep, BOOTSTRAP_NODES};
use crate::{implementation::network_node::NetworkNode, ring::HostID};
use std::io;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::network::ImplementationNetwork;
#[cfg(verus_keep_ghost)]
use crate::{
    implementation::{
        driver_contract::{DriverExecution, DriverSnapshot},
        refinement::model_packet,
    },
    system::{SpecExecution, SpecState, SystemAction},
};

verus! {

/// The scheduled node's output and receipt from one event-loop call.
pub(crate) ghost struct NetworkAction {
    pub after: NetworkNode,
    pub receipt: Option<NodeStep>,
}

impl NetworkAction {
    pub(crate) open spec fn matches_call(self, host: HostID, before: Map<u64, NetworkNode>) -> bool {
        let id = host.value;
        &&& before.contains_key(id)
        &&& before.index(id).host_state().refine().id() == host
        &&& before.index(id).has_verified_state()
        &&& self.after.records_step(&before.index(id), self.receipt)
    }
}

/// Global state at the implementation layer, before projection to Chord packets.
#[cfg(verus_keep_ghost)]
pub(crate) ghost struct ImplementationState {
    pub nodes: Map<u64, NetworkNode>,
    pub network: ImplementationNetwork,
}

#[cfg(verus_keep_ghost)]
impl ImplementationState {
    /// Refine every node's host state and project the concrete send history to protocol packets.
    pub(crate) open spec fn refine(self) -> SpecState {
        self.snapshot().model()
    }

    pub(crate) open spec fn snapshot(self) -> DriverSnapshot {
        DriverSnapshot {
            hosts: self.nodes.map_values(|node: NetworkNode| node.host_state()),
            sent_packets: self.network.packets(),
        }
    }

    pub(crate) open spec fn next(self, edge: nat, host: HostID, action: NetworkAction) -> Option<Self> {
        if action.matches_call(host, self.nodes) && self.network.admits(action.receipt) {
            Some(Self {
                nodes: self.nodes.insert(host.value, action.after),
                network: self.network.after_call(edge, action.receipt),
            })
        } else {
            None
        }
    }
}

/// Edge `t` runs `scheduler(t)` once, from `state_at(t)` to `state_at(t + 1)`.
pub(crate) ghost struct NetworkDriver {
    pub members: [HostID; BOOTSTRAP_NODES],
    pub initial: Map<u64, NetworkNode>,
    pub scheduler: spec_fn(nat) -> HostID,
    pub actions: spec_fn(nat) -> NetworkAction,
}

impl NetworkDriver {
    pub(crate) open spec fn starts_from_bootstrap(self) -> bool {
        let members = self.members@;
        &&& members[0].value < members[1].value < members[2].value < members[3].value
        &&& self.initial.dom() == set![members[0].value, members[1].value, members[2].value, members[3].value]
        &&& forall |i: int| 0 <= i < BOOTSTRAP_NODES ==> {
            let node = #[trigger] self.initial.index(members[i].value);
            node.has_verified_state() && node.step_count() == 0
                && node.bootstrap_members() == self.members && node.bootstrap_index() == i
        }
    }

    pub(crate) open spec fn origin_at(self, t: nat) -> Option<nat> {
        match (self.state_at(t), (self.actions)(t).receipt) {
            (Some(before), Some(step)) => match step.observation.received {
                Some(received) => before.network.origin(received),
                None => None,
            },
            _ => None,
        }
    }

    /// A dispatched frame cites the earlier edge that emitted that occurrence.
    pub(crate) open spec fn is_send_origin(self, t: nat, edge: nat) -> bool {
        edge < t && self.origin_at(t) == Some(edge)
    }

    /// Replay the first `t` calls. An invalid bootstrap or edge invalidates the prefix.
    pub(crate) open spec fn state_at(self, t: nat) -> Option<ImplementationState>
        decreases t,
    {
        if t == 0 {
            if self.starts_from_bootstrap() {
                Some(ImplementationState { nodes: self.initial, network: ImplementationNetwork::init() })
            } else {
                None
            }
        } else {
            let edge = (t - 1) as nat;
            match self.state_at(edge) {
                Some(before) => before.next(edge, (self.scheduler)(edge), (self.actions)(edge)),
                None => None,
            }
        }
    }

    pub(crate) open spec fn valid_step_at(self, t: nat) -> bool {
        self.state_at(t + 1).is_some()
    }

    pub(crate) open spec fn is_valid(self) -> bool {
        self.starts_from_bootstrap()
            && forall |t: nat| #[trigger] self.valid_step_at(t)
    }

    /// Record one actual call in the candidate trace.
    pub(crate) open spec fn with_call(
        self, t: nat, after: &NetworkNode, receipt: Option<NodeStep>,
    ) -> Self {
        let action = NetworkAction { after: *after, receipt };
        Self {
            actions: |edge: nat| if edge == t { action } else { (self.actions)(edge) },
            ..self
        }
    }

    /// Call the scheduled node once. An admitted receipt extends the global trace.
    pub(crate) fn run_once(
        node: &mut NetworkNode,
        Ghost(driver): Ghost<Self>,
        Ghost(t): Ghost<nat>,
    ) -> (result: (io::Result<()>, Ghost<Option<NodeStep>>))
        requires
            old(node).has_verified_state(),
            (driver.scheduler)(t) == old(node).host_state().refine().id(),
            driver.state_at(t) matches Some(before)
                && before.nodes.contains_key((driver.scheduler)(t).value)
                && before.nodes.index((driver.scheduler)(t).value) == *old(node),
        ensures
            final(node).records_step(old(node), result.1@),
            result.0.is_ok() ==> result.1@.is_some(),
            driver.state_at(t).unwrap().network.admits(result.1@)
                ==> driver.with_call(t, final(node), result.1@).valid_step_at(t),
    {
        let ghost before = *node;
        let (status, Ghost(receipt)) = node.step();
        proof { driver.record_call(t, &before, node, receipt); }
        (status, Ghost(receipt))
    }

    pub(crate) open spec fn action_at(self, t: nat) -> SystemAction {
        match (self.actions)(t).receipt {
            Some(step) => match step.observation.action {
                Some(action) => SystemAction::Host {
                    id: (self.scheduler)(t),
                    action,
                    sent: model_packet(step.observation.sent),
                    received_from: self.origin_at(t),
                },
                None => SystemAction::Stutter,
            },
            None => SystemAction::Stutter,
        }
    }

    pub(crate) open spec fn execution(self) -> DriverExecution {
        DriverExecution {
            snapshot: |t: nat| self.state_at(t).unwrap().snapshot(),
            action: |t: nat| self.action_at(t),
        }
    }

    /// Every valid schedule of executable calls projects to a valid Chord execution.
    pub(crate) proof fn refine(self) -> (execution: DriverExecution)
        requires self.is_valid(),
        ensures
            execution == self.execution(),
            execution.protocol_view().is_valid(),
            forall |t: nat| !#[trigger] execution.protocol_view().is_join(t),
            forall |t: nat| #[trigger] execution.protocol_view().trace(t)
                == self.state_at(t).unwrap().refine(),
            forall |t: nat, edge: nat| #[trigger] self.is_send_origin(t, edge)
                ==> ((execution.action)(t) matches SystemAction::Host { received_from: Some(origin), .. }
                    && origin == edge),
    {
        self.prove_driver_conditions();
        let execution = self.execution();
        execution.refine_execution();
        execution
    }

    /// Every projected snapshot satisfies Zave's invariant and its six corollaries.
    /// A list-changing stabilization reply must carry the live sender's current list.
    pub(crate) proof fn refine_with_invariant(self) -> (execution: SpecExecution)
        requires
            self.is_valid(),
            self.execution().protocol_view().list_changing_replies_are_current(),
        ensures
            execution == self.execution().protocol_view(),
            execution.is_valid(),
            forall |t: nat| {
                let state = #[trigger] execution.trace(t);
                &&& state == self.state_at(t).unwrap().refine()
                &&& state.invariant()
                &&& state.no_duplicates()
                &&& state.ordered_successor_lists()
                &&& state.at_least_one_ring()
                &&& state.at_most_one_ring()
                &&& state.ordered_ring()
                &&& state.connected_appendages()
            },
    {
        let driver_execution = self.refine();
        let execution = driver_execution.protocol_view();
        execution.establish_preservation_without_joins();
        assert forall |t: nat| {
            let state = #[trigger] execution.trace(t);
            &&& state.invariant()
            &&& state.no_duplicates()
            &&& state.ordered_successor_lists()
            &&& state.at_least_one_ring()
            &&& state.at_most_one_ring()
            &&& state.ordered_ring()
            &&& state.connected_appendages()
        } by {
            execution.invariant_holds_at(t);
            execution.trace(t).invariant_implies_successor_list_properties();
            execution.trace(t).invariant_implies_ring_properties();
        };
        execution
    }
}

} // verus!
