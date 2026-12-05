//! A stabilization reply can cross an unrelated action before it is handled.

use super::{SpecExecution, SystemAction};
use crate::{hosts::{has_live_successor, HostAction, HostState, R}, ring::HostID, system::SpecState};
use vstd::prelude::*;

verus! {

spec fn bootstrap_host(id: HostID, successors: Seq<HostID>, predecessor: HostID) -> HostState {
    HostState {
        id,
        is_live: true,
        successors,
        predecessor,
        pending_request: None,
        next_request_id: 0,
        handled_rectify_triggers: Set::empty(),
    }
}

proof fn reply_delayed_by_another_hosts_stabilization() {
    broadcast use vstd::map::group_map_lemmas;
    broadcast use vstd::seq::group_seq_axioms;
    broadcast use vstd::set::group_set_lemmas;

    assert((1u64 << crate::ring::M) == 0x8000_0000_0000_0000u64) by (bit_vector);
    let a = HostID { value: 0 };
    let b = HostID { value: 10 };
    let c = HostID { value: 20 };
    let d = HostID { value: 30 };
    let host_a = bootstrap_host(a, seq![b, c, d], d);
    let host_b = bootstrap_host(b, seq![c, d, a], a);
    let host_c = bootstrap_host(c, seq![d, a, b], b);
    let host_d = bootstrap_host(d, seq![a, b, c], c);
    let hosts = Map::empty().insert(a, host_a).insert(b, host_b).insert(c, host_c).insert(d, host_d);
    let initial = SpecState::from_parts(hosts, Set::empty());
    assert(hosts.dom() =~= set![a, b, c, d]);
    initial.init_four_node_ring(a, b, c, d);

    // Tick 0: a asks b for its successor list.
    let (waiting_a, query) = host_a.stabilize_from_successor_req().unwrap();
    let step_0 = SystemAction::Host { id: a, action: HostAction::StartStabilize, sent: query, received_from: None };
    initial.label_host_step(a, waiting_a, HostAction::StartStabilize, query, None);
    let state_1 = SpecState::from_parts(hosts.insert(a, waiting_a), initial.network.insert(query.unwrap()));

    // Tick 1: b answers.
    let reply = host_b.stabilize_from_successor_response(a, b, 0).unwrap();
    host_b.successor_response_has_snapshot(a, 0, reply);
    let answer = HostAction::HandlePacket { packet: query.unwrap() };
    let step_1 = SystemAction::Host { id: b, action: answer, sent: Some(reply), received_from: Some(0) };
    state_1.label_host_step(b, host_b, answer, Some(reply), Some(0));
    assert(state_1.host_states.insert(b, host_b) =~= state_1.host_states);
    let state_2 = SpecState::from_parts(state_1.host_states, state_1.network.insert(reply));

    // Tick 2: c starts an independent stabilization.
    let (waiting_c, other_query) = host_c.stabilize_from_successor_req().unwrap();
    let step_2 = SystemAction::Host { id: c, action: HostAction::StartStabilize, sent: other_query, received_from: None };
    state_2.label_host_step(c, waiting_c, HostAction::StartStabilize, other_query, None);
    let state_3 = SpecState::from_parts(state_2.host_states.insert(c, waiting_c), state_2.network.insert(other_query.unwrap()));
    assert(state_3.host_states.index(c).pending_request.is_some());
    assert(state_2.host_states.index(c).pending_request.is_none());

    // Tick 3: a handles b's reply, two ticks after it was sent.
    let successors = seq![b] + host_b.successors().take((R - 1) as int);
    assert(successors =~= seq![b, c, d]);
    assert(successors.contains(b));
    assert(has_live_successor(state_3.host_states, successors));
    let (ready_a, notification) = waiting_a.stabilize_from_successor_update(
        state_3.host_states, b, a, 0, host_b.successors(), a,
    ).unwrap();
    let handle_reply = HostAction::HandlePacket { packet: reply };
    let step_3 = SystemAction::Host { id: a, action: handle_reply, sent: notification, received_from: Some(1) };
    state_3.label_host_step(a, ready_a, handle_reply, notification, Some(1));
    let state_4 = SpecState::from_parts(state_3.host_states.insert(a, ready_a), state_3.network.insert(notification.unwrap()));

    let states = seq![initial, state_1, state_2, state_3];
    let actions = seq![step_0, step_1, step_2, step_3];
    // Extend the demonstrated prefix with stutters to give a total valid trace.
    let execution = SpecExecution {
        _trace: |t: nat| if t < 4 { states[t as int] } else { state_4 },
        actions: |t: nat| if t < 4 { actions[t as int] } else { SystemAction::Stutter },
    };
    assert forall |t: nat| #[trigger] execution.valid_step_at(t) by {
        if t >= 4 {
            state_4.label_stutter();
        } else {
            assert(t == 0 || t == 1 || t == 2 || t == 3);
        }
    };
    assert(execution.is_valid());
    assert(execution.live_through(a, 2, 3) && execution.live_through(b, 2, 3));
    assert(exists |at: nat| 1 < at <= 1 + 2 && #[trigger] execution.dispatches_send(at, 1)) by {
        assert(execution.dispatches_send(3, 1));
    };
    assert(execution.no_host_action(b, 2, 3)) by {
        assert(!(execution.actions)(2).acts_on(b));
    };
    assert(execution.isolates_stabilization_reply_at(3));
    execution.handled_stabilization_reply_is_current(3, reply, 1);
}

}
