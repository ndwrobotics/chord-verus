//! The scheduled calls of the TCP implementation, indexed by global edge.

#[cfg(verus_keep_ghost)]
#[path = "proofs.rs"]
mod proofs;

use super::{local_trace::NodeStep, BOOTSTRAP_NODES};
use crate::{implementation::network_node::NetworkNode, ring::HostID};
use std::io;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::{
    hosts::Packet,
    implementation::{
        driver_contract::{DriverExecution, DriverSnapshot},
        refinement::model_packet,
    },
    system::SystemAction,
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
        &&& before.index(id).host_state().model().id() == host
        &&& before.index(id).has_verified_state()
        &&& self.after.records_step(&before.index(id), self.receipt)
    }
}

/// Edge `t` runs `scheduler(t)` once, from `nodes_at(t)` to `nodes_at(t + 1)`.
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

    /// Check one executable call against the contract of `NetworkNode::step`.
    pub(crate) open spec fn runs_once_at(self, t: nat) -> bool {
        self.nodes_at(t) matches Some(before)
            && (self.actions)(t).matches_call((self.scheduler)(t), before)
    }

    /// A dispatched frame cites the earlier edge that emitted that occurrence.
    pub(crate) open spec fn is_send_origin(self, t: nat, edge: nat) -> bool {
        &&& edge < t
        &&& (self.actions)(t).receipt matches Some(receive)
        &&& (self.actions)(edge).receipt matches Some(send)
        &&& send.valid()
        &&& receive.observation.received_from == Some(send.position)
        &&& send.observation.sent.is_some()
        &&& receive.observation.action matches Some(action)
        &&& action.received_packet() == model_packet(send.observation.sent)
    }

    pub(crate) open spec fn dispatch_has_origin(self, t: nat) -> bool {
        ((self.actions)(t).receipt matches Some(step) && step.observation.received_from.is_some())
            ==> exists |edge: nat| #[trigger] self.is_send_origin(t, edge)
    }

    /// Replay the first `t` calls. An invalid bootstrap or edge invalidates the prefix.
    pub(crate) open spec fn nodes_at(self, t: nat) -> Option<Map<u64, NetworkNode>>
        decreases t,
    {
        if t == 0 {
            if self.starts_from_bootstrap() { Some(self.initial) } else { None }
        } else {
            let edge = (t - 1) as nat;
            let host = (self.scheduler)(edge);
            let action = (self.actions)(edge);
            match self.nodes_at(edge) {
                Some(before) if action.matches_call(host, before) && self.dispatch_has_origin(edge) =>
                    Some(before.insert(host.value, action.after)),
                _ => None,
            }
        }
    }

    pub(crate) open spec fn valid_step_at(self, t: nat) -> bool {
        self.nodes_at(t + 1).is_some()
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

    /// Call the scheduled node once and establish the local call check for edge `t`.
    /// Notice that with ghost code removed, this is just a call to NetworkNode::step.
    pub(crate) fn run_once(
        node: &mut NetworkNode,
        Ghost(driver): Ghost<Self>,
        Ghost(t): Ghost<nat>,
    ) -> (result: (io::Result<()>, Ghost<Option<NodeStep>>))
        requires
            old(node).has_verified_state(),
            (driver.scheduler)(t) == old(node).host_state().model().id(),
            driver.nodes_at(t) matches Some(nodes)
                && nodes.contains_key((driver.scheduler)(t).value)
                && nodes.index((driver.scheduler)(t).value) == *old(node),
        ensures
            final(node).records_step(old(node), result.1@),
            result.0.is_ok() ==> result.1@.is_some(),
            driver.with_call(t, final(node), result.1@).runs_once_at(t),
    {
        let ghost before = *node;
        let (status, Ghost(receipt)) = node.step();
        proof { driver.record_call(t, &before, node, receipt); }
        (status, Ghost(receipt))
    }

    pub(crate) open spec fn sent_at(self, t: nat) -> Option<Packet> {
        match (self.actions)(t).receipt {
            Some(step) => model_packet(step.observation.sent),
            None => None,
        }
    }

    pub(crate) closed spec fn sent_before(self, t: nat) -> Set<Packet>
        decreases t,
    {
        if t == 0 {
            Set::empty()
        } else {
            let previous = (t - 1) as nat;
            let history = self.sent_before(previous);
            match self.sent_at(previous) {
                Some(packet) => history.insert(packet),
                None => history,
            }
        }
    }

    pub(crate) open spec fn snapshot(self, t: nat) -> DriverSnapshot
        recommends self.nodes_at(t).is_some(),
    {
        DriverSnapshot {
            hosts: self.nodes_at(t).unwrap().map_values(|node: NetworkNode| node.host_state()),
            sent_packets: self.sent_before(t),
        }
    }

    pub(crate) open spec fn action_at(self, t: nat) -> SystemAction {
        match (self.actions)(t).receipt {
            Some(step) => match step.observation.action {
                Some(action) => SystemAction::Host {
                    id: (self.scheduler)(t),
                    action,
                    sent: self.sent_at(t),
                    received_from: if step.observation.received_from.is_some() {
                        Some(choose |edge: nat| #[trigger] self.is_send_origin(t, edge))
                    } else {
                        None
                    },
                },
                None => SystemAction::Stutter,
            },
            None => SystemAction::Stutter,
        }
    }

    pub(crate) open spec fn execution(self) -> DriverExecution {
        DriverExecution {
            snapshot: |t: nat| self.snapshot(t),
            action: |t: nat| self.action_at(t),
        }
    }

    /// Every valid schedule of executable calls projects to a valid Chord execution.
    pub(crate) proof fn refine(self) -> (execution: DriverExecution)
        requires self.is_valid(),
        ensures
            execution == self.execution(),
            execution.protocol_view().is_valid(),
            forall |t: nat, edge: nat| #[trigger] self.is_send_origin(t, edge)
                ==> ((execution.action)(t) matches SystemAction::Host { received_from: Some(origin), .. }
                    && origin == edge),
    {
        self.prove_driver_conditions();
        let execution = self.execution();
        execution.refine_execution();
        execution
    }
}

} // verus!
