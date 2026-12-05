use super::{SpecState, SystemAction};
use crate::{
    hosts::{HostAction, Packet},
    ring::HostID,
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
