//! Proof interface for drivers of the executable Chord hosts.
//!
//! A driver records the actual host map before and after each atomic event and
//! labels the event with the host action, its send, and any receive's send edge.
//! The sent set is ghost history and may include packets the transport has dropped.

use super::HostState;
use crate::{
    hosts::Packet,
    system::SystemAction,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::refinement::model_hosts;
#[cfg(verus_keep_ghost)]
use crate::system::{convergence::{protocol_convergence, stabilization_steps, MaintenanceWindow}, SpecExecution, SpecState};

verus! {

pub(crate) ghost struct DriverSnapshot {
    pub hosts: Map<u64, HostState>,
    pub sent_packets: Set<Packet>,
}

impl DriverSnapshot {
    pub(crate) open spec fn model(self) -> SpecState {
        SpecState::from_parts(model_hosts(self.hosts), self.sent_packets)
    }
}

/// Each event is atomic at its recorded before and after states.
/// Registration installs a fresh inactive host. A host action commits just that
/// host's handler result, using the same pre-state for joins and timeout evidence.
/// A live failure also needs surviving live successors and enough principals.
pub(crate) open spec fn commits_host_action(
    before: SpecState, after: SpecState, label: SystemAction,
) -> bool {
    match label {
        SystemAction::Stutter => after.host_states == before.host_states,
        SystemAction::Register { id } => {
            let registered = after.host_states.index(id);
            !before.host_states.contains_key(id)
                && registered.id() == id && registered.init()
                && after.host_states == before.host_states.insert(id, registered)
        },
        SystemAction::Host { id, action, sent, .. } => {
            let previous = before.host_states.index(id);
            let next = after.host_states.index(id);
            before.host_states.contains_key(id)
                && next.id() == id
                && next.step_with_action(&previous, before.host_states, action, sent)
                && after.host_states == before.host_states.insert(id, next)
                && (before.is_member(id) && !next.is_live() ==> before.failure_guard(id))
        },
    }
}

/// The history grows by the handler's actual send. Handling or discarding a
/// packet requires it to have been sent. The trace also checks its send edge.
pub(crate) open spec fn records_network_action(
    before: SpecState, after: SpecState, label: SystemAction,
) -> bool {
    after.network == (match label.sent_packet() {
        Some(packet) => before.network.insert(packet),
        None => before.network,
    }) && (match label {
        SystemAction::Host { action, .. } => match action.received_packet() {
            Some(packet) => before.network.contains(packet),
            None => true,
        },
        _ => true,
    })
}

/// Lift a committed executable event to a system transition. The host handlers'
/// refinement contracts supply the local transition premise.
pub(super) proof fn refine_driver_step(before: SpecState, after: SpecState, label: SystemAction)
    requires
        commits_host_action(before, after, label),
        records_network_action(before, after, label),
    ensures
        after.next_with_action(before, label),
        after.next(before),
{
    broadcast use vstd::map::group_map_lemmas;

    match label {
        SystemAction::Stutter => before.label_stutter(),
        SystemAction::Register { id } =>
            before.label_registration(id, after.host_states.index(id)),
        SystemAction::Host { id, action, sent, received_from } =>
            before.label_host_step(id, after.host_states.index(id), action, sent, received_from),
    }
}

pub(crate) ghost struct DriverExecution {
    pub snapshot: spec_fn(nat) -> DriverSnapshot,
    pub action: spec_fn(nat) -> SystemAction,
}

impl DriverExecution {
    pub(crate) open spec fn protocol_view(self) -> SpecExecution {
        SpecExecution::from_parts(|t: nat| (self.snapshot)(t).model(), self.action)
    }

    pub(crate) open spec fn starts_from_bootstrap(self) -> bool {
        (self.snapshot)(0).model().init()
    }

    /// The origin check ties each receive to an earlier occurrence of the same
    /// send. A send may be cited again, including after intervening sends.
    pub(crate) open spec fn conforms_at(self, t: nat) -> bool {
        let before = (self.snapshot)(t).model();
        let after = (self.snapshot)(t + 1).model();
        let label = (self.action)(t);
        commits_host_action(before, after, label)
            && records_network_action(before, after, label)
            && label.has_valid_origin(t, self.action)
    }

    proof fn refine_at(self, t: nat)
        requires self.conforms_at(t),
        ensures self.protocol_view().valid_step_at(t),
    {
        refine_driver_step(
            (self.snapshot)(t).model(), (self.snapshot)(t + 1).model(), (self.action)(t),
        );
    }

    /// A finite run with `end` events projects to a packet prefix through state `end`.
    pub(crate) proof fn refine_prefix(self, end: nat)
        requires
            self.starts_from_bootstrap(),
            forall |t: nat| t < end ==> #[trigger] self.conforms_at(t),
        ensures self.protocol_view().valid_packet_prefix(end),
    {
        assert forall |t: nat| t < end implies #[trigger] self.protocol_view().valid_step_at(t) by {
            self.refine_at(t);
        };
    }

    /// Any complete run meeting the driver contract refines the packet model.
    pub(crate) proof fn refine_execution(self)
        requires
            self.starts_from_bootstrap(),
            forall |t: nat| #[trigger] self.conforms_at(t),
        ensures self.protocol_view().is_packet_trace(),
    {
        assert forall |t: nat| #[trigger] self.protocol_view().valid_step_at(t) by {
            self.refine_at(t);
        };
    }

    /// A conforming run with bounded maintenance reaches an ideal suffix.
    pub(crate) proof fn converge(self, window: MaintenanceWindow) -> (finished: nat)
        requires
            self.starts_from_bootstrap(),
            forall |t: nat| #[trigger] self.conforms_at(t),
            self.protocol_view().membership_stable_from(window.stable_from),
            self.protocol_view().bounded_maintenance(window),
            self.protocol_view().list_changing_replies_are_current(),
            window.stable_from + stabilization_steps(
                self.protocol_view().trace(window.stable_from).live_members().len(), window.gap,
            ) <= window.end,
        ensures
            window.stable_from <= finished <= window.stable_from + stabilization_steps(
                self.protocol_view().trace(window.stable_from).live_members().len(), window.gap,
            ),
            self.protocol_view().ideal_from(finished),
    {
        self.refine_execution();
        protocol_convergence(self.protocol_view(), window)
    }
}

} // verus!
