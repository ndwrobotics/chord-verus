//! Proofs that the executable node logs yield a conforming driver prefix.

use super::NetworkDriver;
use crate::{
    hosts,
    implementation::{
        driver_contract::{commits_host_action, records_network_action},
        network_driver::{host_steps::bootstrap_host, BOOTSTRAP_NODES},
        refinement::{model_hosts, model_packet},
    },
    system::SystemAction,
};
use vstd::prelude::*;

verus! {

impl<'a> NetworkDriver<'a> {
    pub(super) proof fn prove_driver_conditions(self)
        requires
            self.nodes_share_bootstrap(),
            self.order_covers_node_logs(),
            self.tcp_dispatches_have_origins(),
        ensures
            self.execution().starts_from_bootstrap(),
            forall |t: nat| t < self.order.len() ==> #[trigger] self.execution().conforms_at(t),
            forall |i: int| 0 <= i < BOOTSTRAP_NODES ==>
                #[trigger] self.hosts_at(self.order.len()).index(self.members()[i].value)
                    == self.nodes@[i].host_state(),
            forall |t: nat, edge: nat| t < self.order.len() && #[trigger] self.is_send_origin(t, edge)
                ==> (self.action_at(t) matches SystemAction::Host { received_from: Some(origin), .. }
                    && origin == edge),
    {
        self.prove_node_logs();
        self.prove_initialization();
        assert forall |t: nat| t < self.order.len() implies #[trigger] self.execution().conforms_at(t) by {
            self.prove_step(t);
        };
        assert forall |i: int| 0 <= i < BOOTSTRAP_NODES implies
            #[trigger] self.hosts_at(self.order.len()).index(self.members()[i].value)
                == self.nodes@[i].host_state() by {
            let id = self.members()[i].value;
            assert(self.traces().contains_key(id));
        };
        assert forall |t: nat, edge: nat| t < self.order.len() && #[trigger] self.is_send_origin(t, edge)
            implies (self.action_at(t) matches SystemAction::Host { received_from: Some(origin), .. }
                && origin == edge) by {
            let chosen = choose |origin: nat| #[trigger] self.is_send_origin(t, origin);
            self.origin_is_unique(t, edge, chosen);
        };
    }

    spec fn valid_node_logs(self) -> bool {
        let members = self.members();
        &&& members[0].value < members[1].value < members[2].value < members[3].value
        &&& self.traces().dom() == set![members[0].value, members[1].value, members[2].value, members[3].value]
        &&& forall |i: int| 0 <= i < BOOTSTRAP_NODES ==> {
            let trace = #[trigger] self.traces().index(members[i].value);
            trace.valid() && trace.members@ == members && trace.index == i
                && trace.last() == self.nodes@[i].host_state()
        }
    }

    proof fn prove_node_logs(self)
        requires self.nodes_share_bootstrap(),
        ensures self.valid_node_logs(),
    {
        broadcast use vstd::map::group_map_lemmas;
        assert forall |i: int| 0 <= i < BOOTSTRAP_NODES implies
            ((#[trigger] self.nodes@[i]).trace().valid()
                && self.nodes@[i].trace().last() == self.nodes@[i].host_state()) by {
            self.nodes@[i].verified_trace_is_valid();
        };
        assert(self.nodes@[0].trace().valid());
        assert forall |i: int| 0 <= i < BOOTSTRAP_NODES implies
            (#[trigger] self.traces().index(self.members()[i].value)) == self.nodes@[i].trace() by {};
    }

    proof fn prove_initialization(self)
        requires self.valid_node_logs(),
        ensures self.execution().starts_from_bootstrap(),
    {
        broadcast use Set::lemma_map_by_contains;
        let members = self.members();
        let states = self.hosts_at(0);
        let initial = (self.execution().snapshot)(0).model();
        let (a, b, c, d) = (members[0], members[1], members[2], members[3]);
        assert(initial.network =~= Set::empty());
        assert(initial.host_states.dom() =~= set![a, b, c, d]);
        assert forall |i: int| 0 <= i < BOOTSTRAP_NODES implies
            (#[trigger] states.index(members[i].value)) == self.traces().index(members[i].value).states[0] by {
            assert(self.local_count(0, members[i].value) == 0);
        };
        assert(bootstrap_host(states.index(a.value).model(), members, 0));
        assert(bootstrap_host(states.index(b.value).model(), members, 1));
        assert(bootstrap_host(states.index(c.value).model(), members, 2));
        assert(bootstrap_host(states.index(d.value).model(), members, 3));
        initial.init_four_node_ring(a, b, c, d);
    }

    proof fn recorded_event_is_valid(self, t: nat)
        requires self.valid_node_logs(), self.scheduled(t),
        ensures ({
            let id = self.order[t as int];
            let trace = self.traces().index(id);
            trace.id().value == id && trace.valid_event(self.local_count(t, id) as int)
        }),
    {
        let id = self.order[t as int];
        let members = self.members();
        assert(id == members[0].value || id == members[1].value
            || id == members[2].value || id == members[3].value);
    }

    proof fn prove_step(self, t: nat)
        requires
            self.valid_node_logs(), self.order_covers_node_logs(), self.tcp_dispatches_have_origins(),
            t < self.order.len(),
        ensures self.execution().conforms_at(t),
    {
        broadcast use Set::lemma_map_by_contains;
        broadcast use vstd::map::group_map_lemmas;
        assert(self.scheduled(t));
        self.recorded_event_is_valid(t);
        let id = self.order[t as int];
        let node = self.traces().index(id);
        let next = node.states[self.local_count(t, id) as int + 1];
        let event = self.observation(t);
        let before = (self.execution().snapshot)(t).model();
        let after = (self.execution().snapshot)(t + 1).model();
        let label = self.action_at(t);

        assert(self.local_count(t + 1, id) == self.local_count(t, id) + 1);
        assert(self.hosts_at(t + 1) =~= self.hosts_at(t).insert(id, next));
        assert(before.host_states.contains_key(node.id()));
        assert(after.host_states =~= model_hosts(self.hosts_at(t)).insert(node.id(), next.model()));
        if let Some(action) = event.action {
            assert(next.model().step_with_action(
                &before.host_states.index(node.id()), before.host_states, action, model_packet(event.sent),
            ));
        } else {
            assert(after.host_states =~= before.host_states);
        }
        assert(commits_host_action(before, after, label));

        if let SystemAction::Host { action, received_from: Some(edge), .. } = label {
            assert(self.is_send_origin(t, edge));
            self.recorded_event_is_valid(edge);
            let packet = action.received_packet().unwrap();
            assert(self.action_at(edge).sent_packet() == Some(packet));
            self.earlier_send_recorded(edge, t, packet);
        }
        assert(records_network_action(before, after, label));
    }

    proof fn earlier_send_recorded(self, edge: nat, t: nat, packet: hosts::Packet)
        requires edge < t, self.action_at(edge).sent_packet() == Some(packet),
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

    proof fn local_count_monotone(self, from: nat, to: nat, id: u64)
        requires from <= to,
        ensures self.local_count(from, id) <= self.local_count(to, id),
        decreases to - from,
    {
        if from < to {
            self.local_count_monotone(from, (to - 1) as nat, id);
        }
    }

    /// The same sender and local event index identify a unique global edge.
    proof fn origin_is_unique(self, t: nat, first: nat, second: nat)
        requires self.is_send_origin(t, first), self.is_send_origin(t, second),
        ensures first == second,
    {
        let sender = self.order[first as int];
        if first < second {
            self.local_count_monotone(first + 1, second, sender);
        } else if second < first {
            self.local_count_monotone(second + 1, first, sender);
        }
    }
}

} // verus!
