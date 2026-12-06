//! Refinement theorem for the executable TCP event loops.

#[path = "proofs.rs"]
mod proofs;

use super::{
    local_trace::{HostObservation, NodeTrace},
    BOOTSTRAP_NODES,
};
use crate::{
    hosts,
    implementation::{
        driver_contract::{DriverExecution, DriverSnapshot},
        network_node::NetworkNode,
        refinement::model_packet,
        HostState,
    },
    ring::HostID,
    system::SystemAction,
};
use vstd::prelude::*;

verus! {

/// A finite run of the executable nodes. `NetworkNode::bind` and
/// `NetworkNode::step` establish and extend the local logs. Each entry in
/// `order` selects the next recorded host event at the named node.
pub(crate) ghost struct NetworkDriver<'a> {
    pub nodes: [&'a NetworkNode; BOOTSTRAP_NODES],
    pub order: Seq<u64>,
}

impl<'a> NetworkDriver<'a> {
    /// The verified loops refine the protocol when they start from the same
    /// bootstrap, the deployment supplies a complete interleaving of their
    /// recorded events, and each dispatch has its actual earlier TCP send.
    pub(crate) proof fn refine(self) -> (execution: DriverExecution)
        requires
            self.nodes_share_bootstrap(),
            self.order_covers_node_logs(),
            self.tcp_dispatches_have_origins(),
        ensures
            execution == self.execution(),
            execution.protocol_view().valid_prefix(self.order.len()),
            forall |i: int| 0 <= i < BOOTSTRAP_NODES ==>
                #[trigger] (execution.snapshot)(self.order.len()).hosts.index(self.members()[i].value)
                    == self.nodes@[i].host_state(),
            forall |t: nat, edge: nat| t < self.order.len() && #[trigger] self.is_send_origin(t, edge)
                ==> ((execution.action)(t) matches SystemAction::Host { received_from: Some(origin), .. }
                    && origin == edge),
    {
        self.prove_driver_conditions();
        let execution = self.execution();
        execution.refine_prefix(self.order.len());
        execution
    }

    /// The executable nodes were initialized from one member table and are
    /// supplied in its clockwise order.
    pub(crate) open spec fn nodes_share_bootstrap(self) -> bool {
        forall |i: int| 0 <= i < BOOTSTRAP_NODES ==> {
            let node = #[trigger] self.nodes@[i];
            node.has_verified_trace()
                && node.trace().members@ == self.members()
                && node.trace().index == i
        }
    }

    /// Each event in the deployment's order selects an available local event,
    /// and the order consumes every event in the node logs.
    pub(crate) open spec fn order_covers_node_logs(self) -> bool {
        (forall |t: nat| t < self.order.len() ==> #[trigger] self.scheduled(t))
            && (forall |id: u64| #[trigger] self.traces().contains_key(id) ==>
                self.local_count(self.order.len(), id) == self.traces().index(id).events.len())
    }

    /// The trusted TCP boundary supplies the send occurrence for each
    /// dispatched frame. That occurrence must precede dispatch in the order.
    pub(crate) open spec fn tcp_dispatches_have_origins(self) -> bool {
        forall |t: nat| t < self.order.len() && (#[trigger] self.observation(t)).received_from.is_some()
            ==> exists |edge: nat| #[trigger] self.is_send_origin(t, edge)
    }

    pub(crate) open spec fn execution(self) -> DriverExecution {
        DriverExecution {
            snapshot: |t: nat| DriverSnapshot {
                hosts: self.hosts_at(t),
                sent_packets: self.sent_before(t),
            },
            action: |t: nat| self.action_at(t),
        }
    }

    pub(crate) open spec fn is_send_origin(self, t: nat, edge: nat) -> bool {
        let received = self.observation(t);
        let sent = self.observation(edge);
        edge < t && (received.received_from matches Some(origin)
            && origin.host == self.order[edge as int]
            && origin.event == self.local_count(edge, origin.host)
            && sent.sent.is_some()
            && (received.action matches Some(action)
                && action.received_packet() == model_packet(sent.sent)))
    }

    pub(crate) open spec fn members(self) -> Seq<HostID> {
        self.nodes@[0].trace().members@
    }

    pub(crate) open spec fn traces(self) -> Map<u64, NodeTrace> {
        let members = self.members();
        map![
            members[0].value => self.nodes@[0].trace(),
            members[1].value => self.nodes@[1].trace(),
            members[2].value => self.nodes@[2].trace(),
            members[3].value => self.nodes@[3].trace(),
        ]
    }

    pub(crate) closed spec fn local_count(self, t: nat, id: u64) -> nat
        decreases t,
    {
        if t == 0 {
            0
        } else {
            let prior = (t - 1) as nat;
            self.local_count(prior, id) + if self.order[prior as int] == id { 1nat } else { 0nat }
        }
    }

    pub(crate) open spec fn scheduled(self, t: nat) -> bool {
        let id = self.order[t as int];
        self.traces().contains_key(id)
            && self.local_count(t, id) < self.traces().index(id).events.len()
    }

    pub(crate) open spec fn observation(self, t: nat) -> HostObservation {
        let id = self.order[t as int];
        self.traces().index(id).events[self.local_count(t, id) as int]
    }

    pub(crate) open spec fn hosts_at(self, t: nat) -> Map<u64, HostState> {
        Map::new(self.traces().dom(),
            |id: u64| self.traces().index(id).states[self.local_count(t, id) as int])
    }

    pub(crate) open spec fn action_at(self, t: nat) -> SystemAction {
        let event = self.observation(t);
        match event.action {
            Some(action) => SystemAction::Host {
                id: self.traces().index(self.order[t as int]).id(),
                action,
                sent: model_packet(event.sent),
                received_from: if event.received_from.is_some() {
                    Some(choose |edge: nat| #[trigger] self.is_send_origin(t, edge))
                } else {
                    None
                },
            },
            None => SystemAction::Stutter,
        }
    }

    pub(crate) closed spec fn sent_before(self, t: nat) -> Set<hosts::Packet>
        decreases t,
    {
        if t == 0 {
            Set::empty()
        } else {
            let edge = (t - 1) as nat;
            let before = self.sent_before(edge);
            match self.action_at(edge).sent_packet() {
                Some(packet) => before.insert(packet),
                None => before,
            }
        }
    }
}

} // verus!
