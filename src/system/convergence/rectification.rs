//! At-most-once handling and eventual liveness of installed predecessors.
//!
//! A notification can outlive its sender. Without duplicate protection, replaying
//! a notification from a failed node could repeatedly install that node as a
//! predecessor, even after membership has stopped changing.
//!
//! 1. The first handling of a trigger starts rectification and records its
//!    sender and sequence number. The record survives failure and rejoin, so a
//!    repeated delivery cannot start a second rectification.
//! 2. Only finitely many triggers were sent before membership stabilized. For
//!    each of those that is ever handled by a surviving host, pick a later
//!    stabilization start at that host. Starting stabilization requires an
//!    idle host, which witnesses that its pending rectification has cleared.
//!    Take a cutoff after all those starts. A delivery can occur arbitrarily
//!    late, so the cutoff depends on the trace.
//! 3. Trace any installation after the cutoff back through the pending request
//!    to the trigger that started it. A trigger from before stable membership
//!    would have had a stabilization start while its request was still pending,
//!    a contradiction. A trigger sent during stable membership came from a live
//!    host that is still live when the installation happens.
//!
//! Recurring stabilization starts are the only fairness premise for this
//! argument. It covers predecessor assignments after either a reply or a
//! timeout on the current predecessor query.

use super::{SpecExecution, SystemAction};
use crate::{hosts::HostAction, ring::HostID};
use vstd::prelude::*;

verus! {

impl SpecExecution {
    /// The receiving host, candidate, and send edge of a handled notification.
    spec fn rectify_handling_at(self, at: nat) -> Option<(HostID, HostID, nat)> {
        match (self.actions)(at) {
            SystemAction::Host {
                id, action: HostAction::HandlePacket { packet }, received_from: Some(origin), ..
            } => match packet.rectify_trigger() {
                Some((candidate, _)) => Some((id, candidate, origin)),
                None => None,
            },
            _ => None,
        }
    }

    spec fn handles_rectify_send(self, at: nat, sent_at: nat) -> bool {
        self.rectify_handling_at(at) matches Some((_, _, origin)) && origin == sent_at
    }

    pub(super) closed spec fn rectify_installation_at(self, at: nat) -> Option<HostID> {
        match (self.actions)(at) {
            SystemAction::Host { id, action, .. } =>
                self.trace(at).host_states.index(id).rectify_installation(action),
            _ => None,
        }
    }

    proof fn handled_trigger_stays_recorded(
        self, id: HostID, trigger: (HostID, nat), from: nat, to: nat,
    )
        requires
            self.is_valid(), from <= to,
            self.trace(from).host_states.contains_key(id),
            self.trace(from).host_states.index(id).handled_rectify_trigger(trigger),
        ensures
            self.trace(to).host_states.contains_key(id),
            self.trace(to).host_states.index(id).handled_rectify_trigger(trigger),
        decreases to - from,
    {
        broadcast use vstd::map::group_map_lemmas;

        if from < to {
            let prev = (to - 1) as nat;
            self.handled_trigger_stays_recorded(id, trigger, from, prev);
            assert(self.valid_step_at(prev));
            if let SystemAction::Host { id: acting, action, sent, .. } = (self.actions)(prev) {
                if acting == id {
                    let before = self.trace(prev).host_states;
                    self.trace(to).host_states.index(id).host_action_keeps_handled_rectify_trigger(
                        &before.index(id), before, action, sent, trigger,
                    );
                }
            }
        }
    }

    proof fn rectify_handling_records_trigger(self, at: nat, sent_at: nat)
        requires self.is_valid(), self.handles_rectify_send(at, sent_at),
        ensures
            sent_at < at,
            (self.actions)(sent_at).sent_packet() matches Some(packet)
                && (packet.rectify_trigger() matches Some(trigger) && {
                let recipient = packet.endpoints().1;
                self.rectify_handling_at(at) == Some((recipient, trigger.0, sent_at))
                    && self.trace(at).host_states.contains_key(recipient)
                    && !self.trace(at).host_states.index(recipient).handled_rectify_trigger(trigger)
                    && self.trace(at + 1).host_states.contains_key(recipient)
                    && self.trace(at + 1).host_states.index(recipient).handled_rectify_trigger(trigger)
            }),
    {
        assert(self.valid_step_at(at));
        if let SystemAction::Host { id, action: HostAction::HandlePacket { packet }, sent, .. }
            = (self.actions)(at)
        {
            let before = self.trace(at).host_states;
            self.trace(at + 1).host_states.index(id).handled_rectify_trigger_effect(
                &before.index(id), before, packet, sent,
            );
        }
    }

    proof fn rectify_send_handled_at_most_once(self, sent_at: nat, first: nat, second: nat)
        requires
            self.is_valid(),
            self.handles_rectify_send(first, sent_at), self.handles_rectify_send(second, sent_at),
        ensures first == second,
    {
        if first != second {
            let earlier = if first < second { first } else { second };
            let later = if first < second { second } else { first };
            self.rectify_handling_records_trigger(earlier, sent_at);
            self.rectify_handling_records_trigger(later, sent_at);
            let packet = (self.actions)(sent_at).sent_packet().unwrap();
            self.handled_trigger_stays_recorded(
                packet.endpoints().1, packet.rectify_trigger().unwrap(), earlier + 1, later,
            );
        }
    }

    /// A pending candidate came from a handled trigger and remains pending until this state.
    proof fn pending_rectify_candidate_origin(self, id: HostID, at: nat, candidate: HostID)
        -> (origin: (nat, nat))
        requires
            self.is_valid(), self.trace(at).is_member(id),
            self.trace(at).host_states.index(id).pending_rectify_candidate() == Some(candidate),
        ensures
            origin.0 < at,
            self.rectify_handling_at(origin.0) == Some((id, candidate, origin.1)),
            forall |t: nat| origin.0 < t <= at ==> self.trace(t).host_states.contains_key(id)
                && #[trigger] self.trace(t).host_states.index(id).pending_rectify_candidate() == Some(candidate),
        decreases at,
    {
        broadcast use vstd::map::group_map_lemmas;

        if at == 0 {
            self.trace(0).host_states.index(id).initial_request_state_has_no_rectify_candidate();
            assert(false);
            return (0, 0);
        }
        let prev = (at - 1) as nat;
        let before = self.trace(prev);
        let after = self.trace(at);
        assert(self.valid_step_at(prev));
        if before.is_member(id) && before.host_states.index(id).pending_rectify_candidate() == Some(candidate) {
            let origin = self.pending_rectify_candidate_origin(id, prev, candidate);
            assert forall |t: nat| origin.0 < t <= at implies self.trace(t).host_states.contains_key(id)
                && #[trigger] self.trace(t).host_states.index(id).pending_rectify_candidate() == Some(candidate) by {
                if t < at {
                    assert(t <= prev);
                    assert(self.trace(t).host_states.index(id).pending_rectify_candidate() == Some(candidate));
                }
            }
            origin
        } else {
            if let SystemAction::Register { .. } = (self.actions)(prev) {
                if !before.host_states.contains_key(id) {
                    after.host_states.index(id).registration_is_inactive();
                    assert(false);
                }
            }
            let (acting, action, sent, received_from) = match (self.actions)(prev) {
                SystemAction::Host { id, action, sent, received_from } => (id, action, sent, received_from),
                _ => {
                    assert(false);
                    return (0, 0);
                },
            };
            assert(acting == id);
            after.host_states.index(id).pending_rectify_candidate_origin_step(
                &before.host_states.index(id), before.host_states, action, sent, candidate,
            );
            assert(received_from.is_some());
            assert forall |t: nat| prev < t <= at implies self.trace(t).host_states.contains_key(id)
                && #[trigger] self.trace(t).host_states.index(id).pending_rectify_candidate() == Some(candidate) by {};
            (prev, received_from.unwrap())
        }
    }

    /// Induct over the finite prefix of send edges. For each trigger handled by
    /// a surviving host, extend the cutoff past a later stabilization start at that host.
    proof fn pre_stability_rectifications_drain(
        self, stable_from: nat, before: nat,
    ) -> (drained_by: nat)
        requires
            self.is_valid(), self.membership_stable_from(stable_from), self.stabilizes_infinitely_often(),
        ensures
            stable_from <= drained_by,
            forall |handled_at: nat, sent_at: nat| sent_at < before
                && #[trigger] self.handles_rectify_send(handled_at, sent_at)
                && self.trace(stable_from).is_member(self.rectify_handling_at(handled_at).unwrap().0)
                ==> exists |start: nat| handled_at < start < drained_by
                    && #[trigger] self.starts_stabilization(self.rectify_handling_at(handled_at).unwrap().0, start),
        decreases before,
    {
        if before == 0 {
            return stable_from;
        }
        let last_send = (before - 1) as nat;
        let previous = self.pre_stability_rectifications_drain(stable_from, last_send);
        let relevant = |at: nat| self.handles_rectify_send(at, last_send)
            && self.trace(stable_from).is_member(self.rectify_handling_at(at).unwrap().0);
        let drained_by = if exists |at: nat| #[trigger] relevant(at) {
            let handled_at = choose |at: nat| #[trigger] relevant(at);
            let recipient = self.rectify_handling_at(handled_at).unwrap().0;
            let from = if handled_at < stable_from { stable_from } else { handled_at + 1 };
            self.same_membership_at(stable_from, stable_from, from);
            let start = self.stabilization_at_or_after(stable_from, from, recipient);
            assert forall |at: nat| #[trigger] self.handles_rectify_send(at, last_send) implies at == handled_at by {
                self.rectify_send_handled_at_most_once(last_send, handled_at, at);
            }
            assert(exists |s: nat| handled_at < s <= start && #[trigger] self.starts_stabilization(recipient, s));
            if previous <= start { start + 1 } else { previous }
        } else {
            previous
        };
        assert forall |at: nat, sent_at: nat| sent_at < before && #[trigger] self.handles_rectify_send(at, sent_at)
            && self.trace(stable_from).is_member(self.rectify_handling_at(at).unwrap().0)
            implies (exists |start: nat| at < start < drained_by
                && #[trigger] self.starts_stabilization(self.rectify_handling_at(at).unwrap().0, start)) by {
            if sent_at == last_send {
                assert(relevant(at));
            }
        }
        drained_by
    }

    /// Once old notifications drain, every rectify assignment installs a live member.
    pub(super) proof fn eventually_rectify_installs_live_predecessors(self, stable_from: nat) -> (from: nat)
        requires
            self.is_valid(), self.membership_stable_from(stable_from), self.stabilizes_infinitely_often(),
        ensures
            stable_from <= from,
            forall |at: nat| from <= at && #[trigger] self.rectify_installation_at(at).is_some()
                ==> self.trace(at + 1).is_member(self.rectify_installation_at(at).unwrap()),
    {
        let from = self.pre_stability_rectifications_drain(stable_from, stable_from);
        assert forall |at: nat| from <= at && #[trigger] self.rectify_installation_at(at).is_some()
            implies self.trace(at + 1).is_member(self.rectify_installation_at(at).unwrap()) by {
            let candidate = self.rectify_installation_at(at).unwrap();
            assert(self.valid_step_at(at));
            let (id, action, sent) = match (self.actions)(at) {
                SystemAction::Host { id, action, sent, .. } => (id, action, sent),
                _ => {
                    assert(false);
                    arbitrary()
                },
            };
            let before = self.trace(at).host_states;
            self.trace(at + 1).host_states.index(id).rectify_installation_effect(
                &before.index(id), before, action, sent,
            );
            self.same_membership_at(stable_from, stable_from, at);
            let (handled_at, sent_at) = self.pending_rectify_candidate_origin(id, at, candidate);
            assert(self.handles_rectify_send(handled_at, sent_at));
            assert(self.handles_rectify_send(handled_at, sent_at));
            if sent_at < stable_from {
                let start = choose |start: nat| handled_at < start < from
                    && #[trigger] self.starts_stabilization(id, start);
                self.stabilization_starts_request(id, start);
                assert(false);
            }
            self.rectify_handling_records_trigger(handled_at, sent_at);
            assert(self.valid_step_at(sent_at));
            if let SystemAction::Host { id: sender, action, sent: Some(packet), .. } = (self.actions)(sent_at) {
                let before_send = self.trace(sent_at).host_states;
                self.trace(sent_at + 1).host_states.index(sender).sent_rectify_trigger_uses_allocated_id(
                    &before_send.index(sender), before_send, action, packet,
                );
                self.same_membership_at(stable_from, sent_at, at + 1);
            }
        }
        from
    }
}

}
