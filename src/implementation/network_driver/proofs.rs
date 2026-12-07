//! Refinement of the scheduled TCP calls to the Chord system specification.

use super::NetworkDriver;
use crate::{
    hosts::Packet,
    implementation::{
        driver_contract::{commits_host_action, records_network_action},
        network_driver::{
            host_steps::bootstrap_host,
            local_trace::{NodeStep, SendOccurrence},
            BOOTSTRAP_NODES,
        },
        network_node::NetworkNode,
    },
    ring::HostID,
    system::SystemAction,
};
use vstd::prelude::*;

verus! {

impl NetworkDriver {
    pub(crate) proof fn record_call(
        self, t: nat, before: &NetworkNode, after: &NetworkNode, receipt: Option<NodeStep>,
    )
        requires
            before.has_verified_state(),
            (self.scheduler)(t) == before.host_state().refine().id(),
            self.state_at(t) matches Some(state)
                && state.nodes.contains_key((self.scheduler)(t).value)
                && state.nodes.index((self.scheduler)(t).value) == *before,
            after.records_step(before, receipt),
        ensures self.state_at(t).unwrap().network.admits(receipt)
            ==> self.with_call(t, after, receipt).valid_step_at(t),
    {
        self.replacing_call_preserves_prefix(t, after, receipt, t);
        let updated = self.with_call(t, after, receipt);
        assert(updated.state_at(t + 1)
            == self.state_at(t).unwrap().next(t, (self.scheduler)(t), (updated.actions)(t)));
    }

    /// A recorded call first affects the implementation state at `edge + 1`.
    proof fn replacing_call_preserves_prefix(
        self, edge: nat, after: &NetworkNode, receipt: Option<NodeStep>, t: nat,
    )
        requires t <= edge,
        ensures self.with_call(edge, after, receipt).state_at(t) == self.state_at(t),
        decreases t,
    {
        if t > 0 {
            let previous = (t - 1) as nat;
            let updated = self.with_call(edge, after, receipt);
            self.replacing_call_preserves_prefix(edge, after, receipt, previous);
            assert((updated.actions)(previous) == (self.actions)(previous));
        }
    }

    pub(super) proof fn prove_driver_conditions(self)
        requires self.is_valid(),
        ensures
            self.execution().starts_from_bootstrap(),
            forall |t: nat| #[trigger] self.execution().conforms_at(t),
            forall |t: nat| !#[trigger] self.execution().protocol_view().is_join(t),
            forall |t: nat, edge: nat| #[trigger] self.is_send_origin(t, edge)
                ==> (self.action_at(t) matches SystemAction::Host { received_from: Some(origin), .. }
                    && origin == edge),
    {
        self.prove_initialization();
        assert forall |t: nat|
            #![trigger self.execution().conforms_at(t)]
            #![trigger self.execution().protocol_view().is_join(t)]
            self.execution().conforms_at(t) && !self.execution().protocol_view().is_join(t) by {
            self.prove_step(t);
        };
        assert forall |t: nat, edge: nat| #[trigger] self.is_send_origin(t, edge)
            implies (self.action_at(t) matches SystemAction::Host { received_from: Some(origin), .. }
                && origin == edge) by {
            assert(self.valid_step_at(t));
            let before = self.state_at(t).unwrap();
            let node = before.nodes.index((self.scheduler)(t).value);
            let action = (self.actions)(t);
            action.after.step_facts(&node, action.receipt);
        };
    }

    proof fn prove_initialization(self)
        requires self.starts_from_bootstrap(),
        ensures self.execution().starts_from_bootstrap(),
    {
        broadcast use Set::lemma_map_by_contains;
        broadcast use Set::lemma_map_contains;
        broadcast use vstd::map::group_map_lemmas;
        let members = self.members@;
        let initial = self.initial;
        let state = self.state_at(0).unwrap().refine();
        let (a, b, c, d) = (members[0], members[1], members[2], members[3]);
        assert(state.host_states.dom() =~= set![a, b, c, d]);
        assert(state.network =~= Set::<Packet>::empty());
        assert forall |i: int| 0 <= i < BOOTSTRAP_NODES implies
            bootstrap_host(#[trigger] state.host_states.index(members[i]), members, i as nat) by {
            let node = initial.index(members[i].value);
            node.initial_host_facts();
        };
        state.init_four_node_ring(a, b, c, d);
    }

    proof fn prove_step(self, t: nat)
        requires self.valid_step_at(t),
        ensures self.execution().conforms_at(t), !self.execution().protocol_view().is_join(t),
    {
        broadcast use Set::lemma_map_by_contains;
        broadcast use vstd::map::group_map_lemmas;
        let state = self.state_at(t).unwrap();
        let before = state.refine();
        let after = self.state_at(t + 1).unwrap().refine();
        let label = self.action_at(t);
        let id = (self.scheduler)(t);
        let old_node = state.nodes.index(id.value);
        let new_node = (self.actions)(t).after;
        let receipt = (self.actions)(t).receipt;
        new_node.step_facts(&old_node, receipt);
        assert(before.host_states.contains_key(id));
        assert(before.host_states.index(id) == old_node.host_state().refine());
        assert(after.host_states =~= before.host_states.insert(id, new_node.host_state().refine()));
        if let Some(step) = receipt {
            if let Some(action) = step.observation.action {
                assert(new_node.host_state().refine().step_with_action(
                    &old_node.host_state().refine(), before.host_states, action, label.sent_packet(),
                ));
            }
        }
        if label == SystemAction::Stutter {
            assert(new_node.host_state().refine() == old_node.host_state().refine());
            assert(after.host_states =~= before.host_states);
        }
        assert(commits_host_action(before, after, label));
        state.network.project_call(t, receipt);
        if let Some(step) = receipt {
            if let Some(received) = step.observation.received {
                self.send_from_history(t, received.from);
                let edge = state.network.origin(received).unwrap();
                assert(edge < t);
                assert(self.action_at(edge).sent_packet() == Some(received.packet.model()));
            }
        }
        assert(records_network_action(before, after, label));
        assert forall |member: HostID| #[trigger] after.is_member(member)
            implies before.is_member(member) by {
            if member == id {
                assert(new_node.host_state().refine().is_live() == old_node.host_state().refine().is_live());
            } else {
                assert(after.host_states.index(member) == before.host_states.index(member));
            }
        };
    }

    /// Each entry comes from the concrete send recorded at a strictly earlier edge.
    proof fn send_from_history(self, t: nat, position: SendOccurrence)
        requires
            self.state_at(t) matches Some(state) && state.network.sends.contains_key(position),
        ensures
            ({
                let send = self.state_at(t).unwrap().network.sends.index(position);
                &&& send.edge < t
                &&& (self.actions)(send.edge).receipt matches Some(step)
                &&& step.observation.action.is_some()
                &&& step.position == position
                &&& step.observation.sent == Some(send.packet)
            }),
        decreases t,
    {
        broadcast use vstd::map::group_map_lemmas;
        if t > 0 {
            let edge = (t - 1) as nat;
            let before = self.state_at(edge).unwrap();
            let action = (self.actions)(edge);
            if action.receipt matches Some(step)
                && step.observation.sent.is_some() && step.position == position
            {
                action.after.step_facts(&before.nodes.index((self.scheduler)(edge).value), action.receipt);
                assert(action.receipt.unwrap().observation.action.is_some());
            } else {
                self.send_from_history(edge, position);
            }
        }
    }
}

} // verus!
