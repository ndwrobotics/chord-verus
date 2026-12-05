use super::{SpecState, SystemAction};
use crate::{
    hosts::{HostAction, Packet},
    ring::{between, HostID},
};
use vstd::prelude::*;

verus! {

proof fn bootstrap_initializes_request_state(state: SpecState, id: HostID)
    requires
        state.init(),
        state.host_states.contains_key(id),
    ensures
        state.host_states.index(id).has_initial_request_state(),
{
}

impl SpecState {
    /// Four live nodes with clockwise successor lists form a valid bootstrap ring.
    pub(crate) proof fn init_four_node_ring(self, a: HostID, b: HostID, c: HostID, d: HostID)
        requires
            a.value < b.value < c.value < d.value,
            self.host_states.dom() == set![a, b, c, d],
            self.network.is_empty(),
            forall |id: HostID| #[trigger] self.host_states.contains_key(id) ==> {
                let host = self.host_states.index(id);
                host.id() == id && host.is_live()
                    && host.has_initial_request_state() && host.has_valid_positions()
            },
            self.host_states.index(a).successors() == seq![b, c, d],
            self.host_states.index(b).successors() == seq![c, d, a],
            self.host_states.index(c).successors() == seq![d, a, b],
            self.host_states.index(d).successors() == seq![a, b, c],
        ensures self.init(),
    {
        broadcast use vstd::map::group_map_lemmas;
        broadcast use vstd::seq::group_seq_axioms;
        broadcast use vstd::set::group_set_lemmas;

        assert forall |member: HostID| #[trigger] self.is_member(member) implies
            self.has_live_successor(member) by {
            let successors = self.host_states.index(member).successors();
            assert(member == a || member == b || member == c || member == d);
            assert(successors[0] == a || successors[0] == b || successors[0] == c
                || successors[0] == d);
            assert(self.host_states.dom().contains(successors[0]));
            assert(self.host_states.contains_key(successors[0]));
            assert(self.is_member(successors[0]));
            assert(successors.contains(successors[0]));
        };
        assert forall |candidate: HostID| #[trigger] self.host_states.contains_key(candidate) implies
            self.is_principal(candidate) by {
            assert(self.is_member(candidate));
            assert forall |member: HostID| #[trigger] self.is_member(member) implies ({
                let list = self.extended_successor_list(member);
                forall |i: int| 0 <= i && i + 1 < list.len() ==>
                    !#[trigger] between(list[i], candidate, list[i + 1])
            }) by {
                let list = self.extended_successor_list(member);
                assert forall |i: int| 0 <= i && i + 1 < list.len() implies
                    !#[trigger] between(list[i], candidate, list[i + 1]) by {
                    let start = list[i];
                    let end = list[i + 1];
                    assert((start == a && end == b) || (start == b && end == c)
                        || (start == c && end == d) || (start == d && end == a));
                };
            };
        };
        assert(self.principals() =~= self.host_states.dom());
        assert(self.host_states.len() == 4);
        assert(self.invariant());
        assert(self.init());
    }

    pub(crate) proof fn label_stutter(self)
        ensures self.next_with_action(self, SystemAction::Stutter), self.next(self),
    {
        assert(self.next_with_action(self, SystemAction::Stutter));
    }

    /// Lift a labelled maintenance action, including a discard, into a system step.
    pub(crate) proof fn label_maintenance_step(
        self, id: HostID, next: crate::hosts::HostState, action: HostAction,
        sent: Option<Packet>, received_from: Option<nat>,
    )
        requires
            self.host_states.contains_key(id),
            next.id() == id,
            next.is_live() == self.host_states.index(id).is_live(),
            next.step_with_action(&self.host_states.index(id), self.host_states, action, sent),
            match action.received_packet() {
                Some(packet) => self.network.contains(packet),
                None => true,
            },
        ensures ({
            let after = SpecState::from_parts(
                self.host_states.insert(id, next),
                match sent {
                    Some(packet) => self.network.insert(packet),
                    None => self.network,
                },
            );
            after.next_with_action(self, SystemAction::Host { id, action, sent, received_from })
                && after.next(self)
        }),
    {
        let after = SpecState::from_parts(
            self.host_states.insert(id, next),
            match sent {
                Some(packet) => self.network.insert(packet),
                None => self.network,
            },
        );
        let label = SystemAction::Host { id, action, sent, received_from };
        assert(after.next_with_action(self, label));
    }

    pub(super) proof fn packet_discard_stutters(
        self, prev: Self, id: HostID, action: HostAction, sent: Option<Packet>,
    )
        requires self.updates_host(prev, id, action, sent), action.is_discard(),
        ensures self == prev,
    {
        broadcast use vstd::map::group_map_lemmas;

        self.host_states.index(id).action_projects_to_step(
            &prev.host_states.index(id), prev.host_states, action, sent,
        );
        assert(self.host_states =~= prev.host_states);
    }
}

proof fn changed_existing_host_takes_step(prev: SpecState, next: SpecState, id: HostID)
    requires
        next.next(prev),
        prev.host_states.contains_key(id),
        next.host_states.get(id) != prev.host_states.get(id),
    ensures
        next.host_states.contains_key(id),
        exists |received: Option<Packet>, sent: Option<Packet>|
            next.host_states.index(id).step(
                &prev.host_states.index(id), prev.host_states, received, sent,
            ),
{
    broadcast use vstd::map::group_map_lemmas;

    let label = choose |label: SystemAction| #[trigger] next.next_with_action(prev, label);
    match label {
        SystemAction::Stutter => {},
        SystemAction::Register { id: registered } => {
            assert(registered != id);
        },
        SystemAction::Host { id: stepped, action, sent, .. } => {
            assert(stepped == id);
            if action.is_discard() {
                next.packet_discard_stutters(prev, id, action, sent);
            } else {
                next.host_states.index(id).action_projects_to_step(
                    &prev.host_states.index(id), prev.host_states, action, sent,
                );
            }
        },
    }
}

}
