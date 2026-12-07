//! Refinement of the scheduled TCP calls to the Chord system specification.

use super::NetworkDriver;
use crate::{
    hosts::Packet,
    implementation::{
        driver_contract::{commits_host_action, records_network_action},
        network_driver::{host_steps::bootstrap_host, local_trace::NodeStep, BOOTSTRAP_NODES},
        network_node::NetworkNode,
    },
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
            (self.scheduler)(t) == before.host_state().model().id(),
            self.nodes_at(t) matches Some(nodes)
                && nodes.contains_key((self.scheduler)(t).value)
                && nodes.index((self.scheduler)(t).value) == *before,
            after.records_step(before, receipt),
        ensures self.with_call(t, after, receipt).runs_once_at(t),
    {
        self.replacing_call_preserves_prefix(t, after, receipt, t);
    }

    /// The output at edge `edge` first affects node states at `edge + 1`.
    proof fn replacing_call_preserves_prefix(
        self, edge: nat, after: &NetworkNode, receipt: Option<NodeStep>, t: nat,
    )
        requires t <= edge,
        ensures self.with_call(edge, after, receipt).nodes_at(t) == self.nodes_at(t),
        decreases t,
    {
        if t > 0 {
            let previous = (t - 1) as nat;
            let updated = self.with_call(edge, after, receipt);
            self.replacing_call_preserves_prefix(edge, after, receipt, previous);
            assert((updated.actions)(previous) == (self.actions)(previous));
            if (self.actions)(previous).receipt matches Some(step)
                && step.observation.received_from.is_some()
            {
                if self.dispatch_has_origin(previous) {
                    let origin = choose |origin: nat| #[trigger] self.is_send_origin(previous, origin);
                    assert(updated.is_send_origin(previous, origin));
                }
                if updated.dispatch_has_origin(previous) {
                    let origin = choose |origin: nat| #[trigger] updated.is_send_origin(previous, origin);
                    assert(self.is_send_origin(previous, origin));
                }
            }
            assert(updated.dispatch_has_origin(previous) == self.dispatch_has_origin(previous));
        }
    }

    pub(super) proof fn prove_driver_conditions(self)
        requires self.is_valid(),
        ensures
            self.execution().starts_from_bootstrap(),
            forall |t: nat| #[trigger] self.execution().conforms_at(t),
            forall |t: nat, edge: nat| #[trigger] self.is_send_origin(t, edge)
                ==> (self.action_at(t) matches SystemAction::Host { received_from: Some(origin), .. }
                    && origin == edge),
    {
        self.prove_initialization();
        assert forall |t: nat| #[trigger] self.execution().conforms_at(t) by {
            self.prove_step(t);
        };
        assert forall |t: nat, edge: nat| #[trigger] self.is_send_origin(t, edge)
            implies (self.action_at(t) matches SystemAction::Host { received_from: Some(origin), .. }
                && origin == edge) by {
            let chosen = choose |origin: nat| #[trigger] self.is_send_origin(t, origin);
            self.origin_is_unique(t, edge, chosen);
        };
    }

    proof fn prove_initialization(self)
        requires self.starts_from_bootstrap(),
        ensures self.execution().starts_from_bootstrap(),
    {
        broadcast use Set::lemma_map_by_contains;
        broadcast use vstd::map::group_map_lemmas;
        let members = self.members@;
        let initial = self.initial;
        let state = self.snapshot(0).model();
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
        ensures self.execution().conforms_at(t),
    {
        broadcast use Set::lemma_map_by_contains;
        broadcast use vstd::map::group_map_lemmas;
        let before = self.snapshot(t).model();
        let after = self.snapshot(t + 1).model();
        let label = self.action_at(t);
        let id = (self.scheduler)(t);
        let old_node = self.nodes_at(t).unwrap().index(id.value);
        let new_node = (self.actions)(t).after;
        let receipt = (self.actions)(t).receipt;
        new_node.step_facts(&old_node, receipt);
        assert(before.host_states.contains_key(id));
        assert(before.host_states.index(id) == old_node.host_state().model());
        assert(after.host_states =~= before.host_states.insert(id, new_node.host_state().model()));
        if let Some(step) = receipt {
            if let Some(action) = step.observation.action {
                assert(new_node.host_state().model().step_with_action(
                    &old_node.host_state().model(), before.host_states, action, self.sent_at(t),
                ));
            }
        }
        if label == SystemAction::Stutter {
            assert(new_node.host_state().model() == old_node.host_state().model());
            assert(after.host_states =~= before.host_states);
        }
        assert(commits_host_action(before, after, label));
        assert(label.sent_packet() == self.sent_at(t));
        assert(self.sent_before(t + 1) == match self.sent_at(t) {
            Some(packet) => self.sent_before(t).insert(packet),
            None => self.sent_before(t),
        });
        if let SystemAction::Host { action, received_from: Some(edge), .. } = label {
            let packet = action.received_packet().unwrap();
            assert(self.is_send_origin(t, edge));
            assert(self.sent_at(edge) == Some(packet));
            assert(self.action_at(edge).sent_packet() == Some(packet));
            self.earlier_send_recorded(edge, t, packet);
        }
        assert(records_network_action(before, after, label));
    }

    proof fn earlier_send_recorded(self, edge: nat, t: nat, packet: Packet)
        requires edge < t, self.sent_at(edge) == Some(packet),
        ensures self.sent_before(t).contains(packet),
        decreases t,
    {
        let last = (t - 1) as nat;
        if edge < last {
            self.earlier_send_recorded(edge, last, packet);
        } else {
            assert(edge == last);
        }
    }

    proof fn count_monotone(self, from: nat, to: nat, id: u64)
        requires
            self.is_valid(),
            from <= to,
            self.nodes_at(from) matches Some(nodes) && nodes.contains_key(id),
        ensures
            self.nodes_at(to) matches Some(nodes) && nodes.contains_key(id),
            self.nodes_at(from).unwrap().index(id).step_count()
                <= self.nodes_at(to).unwrap().index(id).step_count(),
        decreases to - from,
    {
        broadcast use vstd::map::group_map_lemmas;
        if from < to {
            assert(self.valid_step_at(from));
            let before = self.nodes_at(from).unwrap();
            let after = self.nodes_at(from + 1).unwrap();
            if (self.scheduler)(from).value == id {
                after.index(id).step_facts(&before.index(id), (self.actions)(from).receipt);
            } else {
                assert(after.index(id) == before.index(id));
            }
            self.count_monotone(from + 1, to, id);
        }
    }

    /// A sender's local event index identifies one global edge.
    proof fn origin_is_unique(self, t: nat, first: nat, second: nat)
        requires self.is_valid(), self.is_send_origin(t, first), self.is_send_origin(t, second),
        ensures first == second,
    {
        broadcast use vstd::map::group_map_lemmas;
        if first != second {
            let (earlier, later) = if first < second { (first, second) } else { (second, first) };
            assert(self.valid_step_at(earlier));
            assert(self.valid_step_at(later));
            assert(self.is_send_origin(t, earlier));
            assert(self.is_send_origin(t, later));
            let earlier_id = (self.scheduler)(earlier).value;
            let later_id = (self.scheduler)(later).value;
            let earlier_before = self.nodes_at(earlier).unwrap().index(earlier_id);
            let later_before = self.nodes_at(later).unwrap().index(later_id);
            let earlier_action = (self.actions)(earlier);
            let later_action = (self.actions)(later);
            earlier_action.after.step_facts(&earlier_before, earlier_action.receipt);
            later_action.after.step_facts(&later_before, later_action.receipt);
            assert(earlier_id == later_id);
            self.count_monotone(earlier + 1, later, earlier_id);
        }
    }
}

} // verus!
