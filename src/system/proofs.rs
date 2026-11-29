use super::SpecState;
use crate::{hosts::Packet, ring::HostID};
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
}

}
