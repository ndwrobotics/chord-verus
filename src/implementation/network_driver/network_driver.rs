//! A schedule of executable TCP node calls and its refinement theorem.

#[cfg(verus_keep_ghost)]
#[path = "proofs.rs"]
mod proofs;

use super::{local_trace::NodeStep, BOOTSTRAP_NODES};
use crate::{implementation::{network_node::NetworkNode, HostState}, ring::HostID};
use std::io;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use self::proofs::ScheduledStep;
#[cfg(verus_keep_ghost)]
pub(crate) use self::proofs::NodeCalls;
#[cfg(verus_keep_ghost)]
use crate::{
    implementation::{
        driver_contract::{DriverExecution, DriverSnapshot},
        refinement::model_packet,
    },
    system::SystemAction,
};

verus! {

/// The initially bound nodes and the choice of node for each event-loop call.
pub(crate) ghost struct NetworkDriver {
    members: [HostID; BOOTSTRAP_NODES],
    initial: Map<u64, HostState>,
    scheduler: spec_fn(nat) -> HostID,
}

impl NetworkDriver {
    /// Start the bound nodes and run the scheduled node's event loop once per
    /// edge. If TCP dispatches identify their originating sends, the entire
    /// execution refines Chord and uses the receipts returned by those calls.
    pub(crate) proof fn refine(self, calls: NodeCalls) -> (execution: DriverExecution)
        requires
            self.initial_is_bootstrap(),
            calls.starts_from(self),
            forall |t: nat| #[trigger] calls.runs_once_at(self, t),
            calls.tcp_dispatches_have_origins(),
        ensures
            execution == self.execution(calls.receipts),
            execution.protocol_view().is_valid(),
            forall |n: nat| #[trigger] calls.matches_snapshot(self, n),
            forall |t: nat| #[trigger] self.receipt_at(calls.receipts, t) == (calls.receipts)(t),
            forall |t: nat, edge: nat| #[trigger] self.is_send_origin(calls.receipts, t, edge)
                ==> ((execution.action)(t) matches SystemAction::Host { received_from: Some(origin), .. }
                    && origin == edge),
    {
        self.prove_call_correspondence(calls);
        self.prove_driver_conditions(calls.receipts);
        let execution = self.execution(calls.receipts);
        execution.refine_execution();
        execution
    }

    /// Project the nodes initialized by `NetworkNode::bind` into the initial ring.
    pub(crate) proof fn bootstrap(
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
        Self::prove_bootstrap(nodes, scheduler)
    }

    /// Call the selected node's executable event loop once. A receipt is kept
    /// even when an I/O error follows the host transition.
    pub(crate) fn run_once(
        node: &mut NetworkNode,
        Ghost(driver): Ghost<Self>,
        Ghost(receipts): Ghost<spec_fn(nat) -> Option<NodeStep>>,
        Ghost(t): Ghost<nat>,
    ) -> (result: (io::Result<()>, Ghost<Option<NodeStep>>))
        requires
            driver.matches_node(receipts, t, old(node)),
            (driver.schedule())(t) == old(node).host_state().model().id(),
        ensures
            final(node).records_step(old(node), result.1@),
            result.0.is_ok() ==> result.1@.is_some(),
            driver.records_call(receipts, t, old(node), final(node), result.1@),
    {
        let ghost before = *node;
        proof { driver.matched_node_is_verified(receipts, t, &before); }
        let (status, Ghost(receipt)) = node.step();
        proof { driver.record_call(receipts, t, &before, node, receipt); }
        (status, Ghost(receipt))
    }

    pub(crate) closed spec fn schedule(self) -> spec_fn(nat) -> HostID {
        self.scheduler
    }

    /// State zero is bootstrap. To reach state `n`, run the node selected for
    /// edge `n - 1` from the preceding snapshot.
    closed spec fn step_at(self, receipts: spec_fn(nat) -> Option<NodeStep>, n: nat) -> ScheduledStep
        decreases n,
    {
        if n == 0 {
            ScheduledStep::bootstrap(self.initial)
        } else {
            let t = (n - 1) as nat;
            let previous = self.step_at(receipts, t);
            previous.advance((self.scheduler)(t), receipts(t))
        }
    }

    pub(crate) closed spec fn snapshot_at(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, n: nat,
    ) -> DriverSnapshot {
        self.step_at(receipts, n).snapshot
    }

    pub(crate) closed spec fn receipt_at(
        self, receipts: spec_fn(nat) -> Option<NodeStep>, t: nat,
    ) -> Option<NodeStep> {
        self.step_at(receipts, t + 1).receipt
    }

    pub(crate) open spec fn execution(self, receipts: spec_fn(nat) -> Option<NodeStep>) -> DriverExecution {
        DriverExecution {
            snapshot: |n: nat| self.snapshot_at(receipts, n),
            action: |t: nat| self.action_at(receipts, t),
        }
    }

    pub(crate) open spec fn action_at(self, receipts: spec_fn(nat) -> Option<NodeStep>, t: nat) -> SystemAction {
        match self.receipt_at(receipts, t) {
            Some(step) => match step.observation.action {
                Some(action) => SystemAction::Host {
                    id: (self.schedule())(t),
                    action,
                    sent: model_packet(step.observation.sent),
                    received_from: if step.observation.received_from.is_some() {
                        Some(choose |edge: nat| #[trigger] self.is_send_origin(receipts, t, edge))
                    } else {
                        None
                    },
                },
                None => SystemAction::Stutter,
            },
            None => SystemAction::Stutter,
        }
    }
}

} // verus!
