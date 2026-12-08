//! Shared refinement proof for drivers of the executable Chord hosts.
//!
//! Each driver projects its own state and actions. The sent set is ghost history
//! and may include packets the transport has dropped.

use crate::system::{SpecState, SystemAction};
use vstd::prelude::*;

verus! {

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

} // verus!
