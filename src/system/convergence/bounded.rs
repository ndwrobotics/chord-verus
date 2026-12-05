//! A finite convergence bound for the serialized maintenance scheduler.

use super::{at_most_k_until_live_succ, SpecExecution, SpecState, SystemAction};
use crate::{
    hosts::{HostAction, R},
    ring::{between, HostID},
    system::{FiniteExecution, MaintenanceRounds},
};
use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;

verus! {

// The final state stutters so that the finite argument can use local lemmas
// about SpecExecution. No stabilization fairness is assumed for this extension.
impl FiniteExecution {
    proof fn stutter_after(self, start: nat) -> (exec: SpecExecution)
        requires self.is_valid(), start <= self.actions.len(), self.stable_between(start, self.actions.len()),
        ensures
            exec.is_valid(), exec.invariant_preservation_assumptions(), exec.membership_stable_from(start),
            forall |t: nat| t <= self.actions.len() ==> #[trigger] exec.trace(t) == self.states[t as int],
            forall |t: nat| t < self.actions.len() ==> #[trigger] (exec.actions)(t) == self.actions[t as int],
            forall |t: nat| self.actions.len() <= t ==> #[trigger] (exec.actions)(t) == SystemAction::Stutter,
    {
        broadcast use vstd::seq::group_seq_axioms;
        let end = self.actions.len();
        let exec = SpecExecution {
            _trace: |t: nat| if t <= end { self.states[t as int] } else { self.states[end as int] },
            actions: |t: nat| if t < end { self.actions[t as int] } else { SystemAction::Stutter },
        };
        assert forall |edge: nat| #[trigger] exec.valid_step_at(edge)
            && (!exec.is_join(edge) ==> exec.trace(edge + 1).next_non_join_with_current_replies(exec.trace(edge))) by {
            let before = exec.trace(edge);
            let after = exec.trace(edge + 1);
            let label = (exec.actions)(edge);
            if edge < end {
                assert(self.valid_edge(edge));
                if let SystemAction::Host { received_from: Some(origin), .. } = label {
                    assert(origin < edge);
                    assert((exec.actions)(origin) == self.actions[origin as int]);
                }
                if let SystemAction::Host { id, action: HostAction::Join { .. }, .. } = label {
                    assert(!before.is_member(id) && after.is_member(id));
                    assert(exec.is_join(edge));
                }
            } else {
                after.label_non_join_with_current_reply(before, label);
            }
        };
        assert forall |edge: nat| !#[trigger] exec.is_join(edge) implies
            exec.trace(edge + 1).next_non_join_with_current_replies(exec.trace(edge)) by {
            assert(exec.valid_step_at(edge));
        };
        assert forall |t: nat| start <= t implies !#[trigger] exec.is_join(t) && !exec.is_fail(t) by {
            let a = if t <= end { t } else { end };
            let b = if t + 1 <= end { t + 1 } else { end };
            assert(self.states[a as int].same_membership(self.states[start as int]));
            assert(self.states[b as int].same_membership(self.states[start as int]));
        };
        exec
    }
}

impl SpecExecution {
    proof fn bound_live_heads(self, start: nat)
        requires self.is_valid(), self.invariant_preservation_assumptions(),
        ensures at_most_k_until_live_succ(start, (R - 1) as nat, self),
    {
        self.invariant_holds_at(start);
        let state = self.trace(start);
        state.well_formed_hosts_have_fixed_successor_lengths();
        assert forall |id: HostID| state.is_member(id) implies
            exists |index: int| #[trigger] state.is_best_succ(id, index) && index <= R - 1 by {
            state.best_successor_is_live(id);
        };
    }

    proof fn bounded_live_head_round(self, stable_from: nat, from: nat, end: nat, bound: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            self.membership_stable_from(stable_from), stable_from <= from < end, bound > 0,
            at_most_k_until_live_succ(from, bound, self), self.trace(end).members_idle(),
            forall |id: HostID| #[trigger] self.trace(from).is_member(id) ==> exists |at: nat|
                from <= at < end && #[trigger] self.starts_stabilization(id, at),
        ensures at_most_k_until_live_succ(end, (bound - 1) as nat, self),
    {
        self.same_membership_at(stable_from, from, end);
        assert forall |id: HostID| #[trigger] self.trace(end).is_member(id) implies
            exists |index: int| #[trigger] self.trace(end).is_best_succ(id, index) && index <= bound - 1 by {
            assert(self.trace(from).is_member(id));
            let at = choose |at: nat| from <= at < end && #[trigger] self.starts_stabilization(id, at);
            self.trace(end).host_states.index(id).idle_has_no_pending_queries();
            self.completed_stabilization_improves_bound(stable_from, from, at, end, id, bound);
        };
    }
}

/// The stable live set bounds each clockwise arc's length in member positions.
spec fn skipped(members: Set<HostID>, from: HostID, end: HostID) -> Set<HostID> {
    members.filter(|id: HostID| between(from, id, end))
}

spec fn neighbor_rank(state: SpecState, members: Set<HostID>, id: HostID) -> nat {
    let (succ, pred) = state.neighbors(id);
    skipped(members, id, succ).len() + if members.contains(pred) {
        skipped(members, pred, id).len()
    } else {
        members.len() + 1
    }
}

proof fn smaller_arcs_decrease_rank(before: SpecState, after: SpecState, members: Set<HostID>, id: HostID)
    requires
        forall |peer: HostID| #[trigger] members.contains(peer) == after.is_member(peer),
        ({
            let (old_succ, old_pred) = before.neighbors(id);
            let (succ, pred) = after.neighbors(id);
            (succ != old_succ ==> members.contains(succ) && between(id, succ, old_succ))
                && (pred != old_pred ==> members.contains(pred)
                    && (!members.contains(old_pred) || between(old_pred, pred, id)))
        }),
    ensures
        neighbor_rank(after, members, id) <= neighbor_rank(before, members, id),
        after.neighbors(id) != before.neighbors(id) ==>
            neighbor_rank(after, members, id) < neighbor_rank(before, members, id),
{
    broadcast use vstd::set::group_set_lemmas;
    let (old_succ, old_pred) = before.neighbors(id);
    let (succ, pred) = after.neighbors(id);
    if succ != old_succ {
        let old_arc = skipped(members, id, old_succ);
        let new_arc = skipped(members, id, succ);
        assert forall |peer: HostID| #[trigger] new_arc.contains(peer) implies old_arc.contains(peer) by {
            assert(between(id, peer, succ));
        };
        assert(old_arc.contains(succ) && !new_arc.contains(succ));
        new_arc.lemma_subset_not_in_lt(old_arc, succ);
    }
    if pred != old_pred {
        let new_arc = skipped(members, pred, id);
        if members.contains(old_pred) {
            let old_arc = skipped(members, old_pred, id);
            assert forall |peer: HostID| #[trigger] new_arc.contains(peer) implies old_arc.contains(peer) by {
                assert(between(pred, peer, id));
            };
            assert(old_arc.contains(pred) && !new_arc.contains(pred));
            new_arc.lemma_subset_not_in_lt(old_arc, pred);
        } else {
            lemma_len_subset(new_arc, members);
        }
    }
}

spec fn total_rank(state: SpecState, members: Set<HostID>, remaining: Set<HostID>) -> nat
    decreases remaining.len(),
{
    if remaining.len() == 0 {
        0
    } else {
        let id = remaining.choose();
        neighbor_rank(state, members, id) + total_rank(state, members, remaining.remove(id))
    }
}

proof fn total_rank_decreases(before: SpecState, after: SpecState, members: Set<HostID>, remaining: Set<HostID>)
    requires
        forall |id: HostID| #[trigger] remaining.contains(id) ==>
            neighbor_rank(after, members, id) <= neighbor_rank(before, members, id)
                && (after.neighbors(id) != before.neighbors(id) ==>
                    neighbor_rank(after, members, id) < neighbor_rank(before, members, id)),
    ensures
        total_rank(after, members, remaining) <= total_rank(before, members, remaining),
        (exists |id: HostID| #[trigger] remaining.contains(id) && after.neighbors(id) != before.neighbors(id))
            ==> total_rank(after, members, remaining) < total_rank(before, members, remaining),
    decreases remaining.len(),
{
    broadcast use vstd::set::group_set_lemmas;
    if remaining.len() > 0 {
        let id = remaining.choose();
        let rest = remaining.remove(id);
        total_rank_decreases(before, after, members, rest);
        if let Some(changed) = (if exists |peer: HostID| #[trigger] remaining.contains(peer)
            && after.neighbors(peer) != before.neighbors(peer)
        {
            Some(choose |peer: HostID| #[trigger] remaining.contains(peer) && after.neighbors(peer) != before.neighbors(peer))
        } else { None }) {
            assert(changed == id || rest.contains(changed));
        }
    } else {
        remaining.lemma_len0_is_empty();
    }
}

proof fn total_rank_bounded(state: SpecState, members: Set<HostID>, remaining: Set<HostID>)
    ensures total_rank(state, members, remaining) <= remaining.len() * (2 * members.len() + 1),
    decreases remaining.len(),
{
    broadcast use vstd::set::group_set_lemmas;
    if remaining.len() > 0 {
        let id = remaining.choose();
        let rest = remaining.remove(id);
        total_rank_bounded(state, members, rest);
        let (succ, pred) = state.neighbors(id);
        lemma_len_subset(skipped(members, id, succ), members);
        lemma_len_subset(skipped(members, pred, id), members);
        assert(neighbor_rank(state, members, id) <= 2 * members.len() + 1);
        let width = (2 * members.len() + 1) as int;
        let count = remaining.len() as int;
        let smaller = rest.len() as int;
        assert(count == smaller + 1);
        assert(count * width == smaller * width + width) by (nonlinear_arith)
            requires count == smaller + 1;

    }
}


pub(crate) open spec fn repair_round_bound(registered: nat) -> nat {
    (registered * (2 * registered + 1) + 2 * R - 1) as nat
}

impl MaintenanceRounds {
    proof fn start_in_round(self, exec: SpecExecution, index: int, id: HostID) -> (edge: nat)
        requires
            self.covers_round(index),
            self.boundaries[index + 1] <= self.trace.actions.len(),
            self.trace.states[self.boundaries[index] as int].is_member(id),
            forall |t: nat| t < self.trace.actions.len() ==> #[trigger] (exec.actions)(t) == self.trace.actions[t as int],
        ensures
            self.boundaries[index] <= edge < self.boundaries[index + 1],
            exec.starts_stabilization(id, edge),
    {
        let from = self.boundaries[index];
        let until = self.boundaries[index + 1];
        let at = choose |at: int| from <= at < until && #[trigger] self.trace.actions[at].starts_stabilization(id);
        assert((exec.actions)(at as nat) == self.trace.actions[at]);
        at as nat
    }

    proof fn repair_live_heads(self, exec: SpecExecution, start: nat, rounds: nat, through: nat)
        requires
            self.certifies(start, rounds), through <= R - 1, through <= rounds,
            exec.is_valid(), exec.invariant_preservation_assumptions(), exec.membership_stable_from(start),
            forall |t: nat| t <= self.trace.actions.len() ==> #[trigger] exec.trace(t) == self.trace.states[t as int],
            forall |t: nat| t < self.trace.actions.len() ==> #[trigger] (exec.actions)(t) == self.trace.actions[t as int],
        ensures at_most_k_until_live_succ(self.boundaries[through as int], (R - 1 - through) as nat, exec),
        decreases through,
    {
        if through == 0 {
            exec.bound_live_heads(start);
        } else {
            let prev = (through - 1) as nat;
            self.repair_live_heads(exec, start, rounds, prev);
            let from = self.boundaries[prev as int];
            let end = self.boundaries[through as int];
            assert(self.covers_round(prev as int));
            assert(exec.trace(from) == self.trace.states[from as int]);
            assert(exec.trace(end) == self.trace.states[end as int]);
            assert forall |id: HostID| #[trigger] exec.trace(from).is_member(id) implies exists |edge: nat|
                from <= edge < end && #[trigger] exec.starts_stabilization(id, edge) by {
                self.start_in_round(exec, prev as int, id);
            };
            exec.bounded_live_head_round(start, from, end, (R - 1 - prev) as nat);
        }
    }
}

impl SpecExecution {
    proof fn total_rank_step(
        self, stable: nat, live_heads: nat, edge: nat, members: Set<HostID>,
    )
        requires
            self.neighbor_repair_from(stable, live_heads), live_heads <= edge,
            forall |id: HostID| #[trigger] members.contains(id) == self.trace(live_heads).is_member(id),
        ensures
            total_rank(self.trace(edge + 1), members, members) <= total_rank(self.trace(edge), members, members),
            (exists |id: HostID| #[trigger] members.contains(id)
                && self.trace(edge + 1).neighbors(id) != self.trace(edge).neighbors(id)) ==>
                total_rank(self.trace(edge + 1), members, members) < total_rank(self.trace(edge), members, members),
    {
        let before = self.trace(edge);
        let after = self.trace(edge + 1);
        self.same_membership_at(stable, live_heads, edge);
        self.same_membership_at(stable, live_heads, edge + 1);
        assert forall |id: HostID| #[trigger] members.contains(id) == after.is_member(id) by {
            assert(members.contains(id) == self.trace(live_heads).is_member(id));
        };
        assert forall |id: HostID| #[trigger] members.contains(id) implies
            neighbor_rank(after, members, id) <= neighbor_rank(before, members, id)
                && (after.neighbors(id) != before.neighbors(id) ==>
                    neighbor_rank(after, members, id) < neighbor_rank(before, members, id)) by {
            self.neighbor_step_effect(stable, live_heads, edge, id);
            self.first_successor_stays_live(stable, live_heads, edge + 1, id);
            let (succ, pred) = after.neighbors(id);
            let (_, old_pred) = before.neighbors(id);
            assert(members.contains(succ));
            assert(members.contains(old_pred) == before.is_member(old_pred));
            if pred != old_pred {
                assert(after.is_member(pred));
                assert(members.contains(pred));
            }
            smaller_arcs_decrease_rank(before, after, members, id);
        };
        total_rank_decreases(before, after, members, members);
    }

    proof fn rank_over_time(
        self, stable: nat, live_heads: nat, from: nat, end: nat, members: Set<HostID>,
    )
        requires
            self.neighbor_repair_from(stable, live_heads), live_heads <= from <= end,
            forall |id: HostID| #[trigger] members.contains(id) == self.trace(live_heads).is_member(id),
        ensures
            total_rank(self.trace(end), members, members) <= total_rank(self.trace(from), members, members),
            total_rank(self.trace(end), members, members) == total_rank(self.trace(from), members, members)
                ==> self.neighbors_fixed_through(from, end),
        decreases end - from,
    {
        if from < end {
            let prev = (end - 1) as nat;
            self.rank_over_time(stable, live_heads, from, prev, members);
            self.total_rank_step(stable, live_heads, prev, members);
            if total_rank(self.trace(end), members, members) == total_rank(self.trace(from), members, members) {
                self.same_membership_at(stable, live_heads, from);
                assert forall |t: nat, id: HostID| from <= t <= end && self.trace(from).is_member(id)
                    implies #[trigger] self.trace(t).neighbors(id) == self.trace(from).neighbors(id) by {
                    if t == end {
                        assert(members.contains(id));
                        assert(self.trace(end).neighbors(id) == self.trace(prev).neighbors(id));
                    }
                };
            }
        }
    }
}

impl MaintenanceRounds {
    proof fn find_quiet_round(
        self, exec: SpecExecution, stable: nat, first: nat, through: nat, rounds: nat, members: Set<HostID>,
    ) -> (quiet: Option<nat>)
        requires
            self.certifies(stable, rounds), first <= through <= rounds,
            exec.neighbor_repair_from(stable, self.boundaries[first as int]),
            forall |id: HostID| #[trigger] members.contains(id) == exec.trace(self.boundaries[first as int]).is_member(id),
        ensures
            if let Some(index) = quiet {
                first <= index < through && exec.neighbors_fixed_through(self.boundaries[index as int], self.boundaries[index as int + 1])
            } else {
                total_rank(exec.trace(self.boundaries[through as int]), members, members) + through - first
                    <= total_rank(exec.trace(self.boundaries[first as int]), members, members)
            },
        decreases through - first,
    {
        if first == through {
            return None;
        }
        let prev = (through - 1) as nat;
        let quiet = self.find_quiet_round(exec, stable, first, prev, rounds, members);
        if quiet.is_some() {
            return quiet;
        }
        self.boundaries_ordered(stable, rounds, first, prev);
        assert(self.covers_round(prev as int));
        let from = self.boundaries[prev as int];
        let end = self.boundaries[through as int];
        exec.rank_over_time(stable, self.boundaries[first as int], from, end, members);
        if total_rank(exec.trace(from), members, members) == total_rank(exec.trace(end), members, members) {
            Some(prev)
        } else {
            None
        }
    }

    proof fn boundaries_ordered(self, stable: nat, rounds: nat, from: nat, to: nat)
        requires self.certifies(stable, rounds), from <= to <= rounds,
        ensures self.boundaries[from as int] <= self.boundaries[to as int],
        decreases to - from,
    {
        if from < to {
            self.boundaries_ordered(stable, rounds, from, (to - 1) as nat);
            assert(self.covers_round(to as int - 1));
        }
    }

    proof fn correct_at_quiet_round(
        self, exec: SpecExecution, stable: nat, heads: nat, quiet: nat, rounds: nat,
    )
        requires
            self.certifies(stable, rounds), heads <= quiet < rounds,
            exec.neighbor_repair_from(stable, self.boundaries[heads as int]),
            exec.neighbors_fixed_through(self.boundaries[quiet as int], self.boundaries[quiet as int + 1]),
            forall |t: nat| t <= self.trace.actions.len() ==> #[trigger] exec.trace(t) == self.trace.states[t as int],
            forall |t: nat| t < self.trace.actions.len() ==> #[trigger] (exec.actions)(t) == self.trace.actions[t as int],
        ensures forall |id: HostID| exec.trace(self.boundaries[quiet as int]).is_member(id)
            ==> #[trigger] exec.trace(self.boundaries[quiet as int]).has_correct_neighbors(id),
    {
        let from = self.boundaries[quiet as int];
        let end = self.boundaries[quiet as int + 1];
        assert(self.covers_round(quiet as int));
        assert(exec.trace(from) == self.trace.states[from as int]);
        assert(exec.trace(end) == self.trace.states[end as int]);
        assert(exec.trace(end).members_idle());
        self.boundaries_ordered(stable, rounds, heads, quiet);
        exec.live_heads_persist(stable, self.boundaries[heads as int], from);
        exec.quiet_round_dispatches(self, quiet, rounds, stable);
        assert forall |id: HostID| #[trigger] exec.trace(from).is_member(id) implies
            exists |at: nat| from <= at < end && #[trigger] exec.starts_stabilization(id, at) by {
            let at = self.start_in_round(exec, quiet as int, id);
        };
        exec.quiet_schedule_guarantees_correct_neighbors(stable, from, end);
    }
}

impl SpecExecution {
    proof fn quiet_schedule_guarantees_correct_neighbors(self, stable: nat, from: nat, end: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(), self.membership_stable_from(stable),
            stable <= from < end, self.neighbors_fixed_through(from, end),
            at_most_k_until_live_succ(from, 0, self), self.trace(end).members_idle(),
            forall |id: HostID| #[trigger] self.trace(from).is_member(id) ==>
                exists |at: nat| from <= at < end && #[trigger] self.starts_stabilization(id, at),
            forall |edge: nat| from <= edge < end
                && (#[trigger] (self.actions)(edge).sent_packet() matches Some(packet)
                    && self.trace(edge + 1).is_member(packet.dst))
                ==> edge + 1 < end && self.dispatches_send(edge + 1, edge),
        ensures forall |id: HostID| self.trace(from).is_member(id)
            ==> #[trigger] self.trace(from).has_correct_neighbors(id),
    {
        hide(SpecState::best_succ);
        hide(SpecState::one_live_successor);
        hide(at_most_k_until_live_succ);

        let state = self.trace(from);
        self.invariant_holds_at(from);
        state.well_formed_hosts_have_fixed_successor_lengths();
        state.invariant_implies_successor_list_properties();
        assert forall |id: HostID| state.is_member(id) implies
            #[trigger] state.best_succ(id) matches Some(successor)
                && state.host_states.index(successor).predecessor() == id by {
            let at = choose |at: nat| from <= at < end && #[trigger] self.starts_stabilization(id, at);
            self.live_first_is_best(from, id);
            state.first_successor_is_not_self(id);
            self.quiet_round_is_reciprocal(stable, from, end, id, at);
        };
        assert(state.reciprocal_best_successors());
        self.reciprocal_snapshot_is_correct(from);
    }

    proof fn live_heads_persist(self, stable: nat, from: nat, end: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            self.membership_stable_from(stable), stable <= from <= end,
            at_most_k_until_live_succ(from, 0, self),
        ensures at_most_k_until_live_succ(end, 0, self),
    {
        self.same_membership_at(stable, from, end);
        assert forall |id: HostID| #[trigger] self.trace(end).is_member(id) implies
            exists |index: int| #[trigger] self.trace(end).is_best_succ(id, index) && index <= 0 by {
            assert(self.trace(from).is_member(id));
            self.live_first_is_best(from, id);
            let index = self.best_successor_index_at_most(stable, from, end, id, 0);
            assert(index == 0);
        };
    }

    proof fn quiet_round_dispatches(self, rounds: MaintenanceRounds, index: nat, total: nat, stable: nat)
        requires
            rounds.certifies(stable, total), index < total,
            forall |t: nat| t <= rounds.trace.actions.len() ==> #[trigger] self.trace(t) == rounds.trace.states[t as int],
            forall |t: nat| t < rounds.trace.actions.len() ==> #[trigger] (self.actions)(t) == rounds.trace.actions[t as int],
        ensures ({
            let from = rounds.boundaries[index as int];
            let end = rounds.boundaries[index as int + 1];
            forall |edge: nat| from <= edge < end
                && (#[trigger] (self.actions)(edge).sent_packet() matches Some(packet)
                    && self.trace(edge + 1).is_member(packet.dst))
                ==> edge + 1 < end && self.dispatches_send(edge + 1, edge)
        }),
    {
        let from = rounds.boundaries[index as int];
        let end = rounds.boundaries[index as int + 1];
        assert(rounds.covers_round(index as int));
        assert forall |edge: nat| from <= edge < end
            && (#[trigger] (self.actions)(edge).sent_packet() matches Some(packet)
                && self.trace(edge + 1).is_member(packet.dst))
            implies edge + 1 < end && self.dispatches_send(edge + 1, edge) by {
            assert((self.actions)(edge) == rounds.trace.actions[edge as int]);
            assert(self.trace(edge + 1) == rounds.trace.states[edge as int + 1]);
            assert(edge + 1 < end);
            assert((self.actions)(edge + 1) == rounds.trace.actions[edge as int + 1]);
        };
    }
}

proof fn correct_total_rank_is_zero(state: SpecState, members: Set<HostID>, remaining: Set<HostID>)
    requires
        forall |id: HostID| #[trigger] members.contains(id) == state.is_member(id),
        forall |id: HostID| remaining.contains(id) ==> #[trigger] state.has_correct_neighbors(id),
    ensures total_rank(state, members, remaining) == 0,
    decreases remaining.len(),
{
    broadcast use vstd::set::group_set_lemmas;
    if remaining.len() > 0 {
        let id = remaining.choose();
        vstd::set::lemma_set_choose_len(remaining);
        assert(remaining.contains(id));
        let (succ, pred) = state.neighbors(id);
        let succ_arc = skipped(members, id, succ);
        let pred_arc = skipped(members, pred, id);
        assert(state.has_correct_neighbors(id));
        assert(state.is_member(pred));
        assert(members.contains(pred));
        assert(succ_arc =~= Set::empty()) by {
            assert forall |peer: HostID| #[trigger] succ_arc.contains(peer) implies false by {
                assert(state.is_member(peer));
                assert(between(id, peer, succ));
            };
        };
        assert(pred_arc =~= Set::empty()) by {
            assert forall |peer: HostID| #[trigger] pred_arc.contains(peer) implies false by {
                assert(state.is_member(peer));
                assert(between(pred, peer, id));
            };
        };
        let rest = remaining.remove(id);
        assert forall |peer: HostID| rest.contains(peer) implies
            #[trigger] state.has_correct_neighbors(peer) by {
            assert(remaining.contains(peer));
        };
        correct_total_rank_is_zero(state, members, rest);
    }
}

impl SpecExecution {
    proof fn correct_neighbors_persist(self, stable: nat, heads: nat, correct: nat, members: Set<HostID>)
        requires
            self.neighbor_repair_from(stable, heads), heads <= correct,
            forall |id: HostID| #[trigger] members.contains(id) == self.trace(heads).is_member(id),
            forall |id: HostID| self.trace(correct).is_member(id) ==> #[trigger] self.trace(correct).has_correct_neighbors(id),
        ensures
            at_most_k_until_live_succ(correct, 0, self), self.membership_stable_from(correct),
            self.neighbors_fixed_from(correct),
            forall |at: nat, id: HostID| correct <= at && #[trigger] self.trace(at).is_member(id)
                ==> self.trace(at).has_correct_neighbors(id),
    {
        self.same_membership_at(stable, heads, correct);
        let fixed = self.trace(correct);
        self.live_heads_persist(stable, heads, correct);
        correct_total_rank_is_zero(fixed, members, members);
        assert forall |end: nat| correct <= end implies #[trigger] self.neighbors_fixed_through(correct, end) by {
            self.rank_over_time(stable, heads, correct, end, members);
        };
        self.all_intervals_fixed_implies_neighbors_fixed(correct);
        self.fixed_correct_neighbors_remain_correct(stable, correct);
    }

    #[verifier::spinoff_prover]
    proof fn ideal_prefixes_persist(self, from: nat, length: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            self.live_successors_fixed_from(from), self.trace(from).is_ideal(), 1 <= length <= R,
        ensures self.successor_prefixes_from(from, from, length),
        decreases length,
    {
        hide(SpecState::is_ideal);
        hide(SpecState::has_successor_prefix);

        if length == 1 {
            self.first_prefix_persists(from, from);
        } else {
            self.ideal_prefixes_persist(from, (length - 1) as nat);
            let ring = self.trace(from);
            assert forall |at: nat, id: HostID| from <= at && #[trigger] self.trace(at).is_member(id)
                implies self.trace(at).has_successor_prefix(ring, id, length) by {
                self.same_membership_at(from, from, at);
                assert(ring.is_member(id));
                self.live_first_is_best(from, id);
                let successor = ring.neighbors(id).0;
                assert(ring.is_member(successor));
                assert(ring.has_successor_prefix(ring, successor, (length - 1) as nat));
                ring.ideal_list_is_successor_copy(id);
                self.copy_extends_successor_prefix(from, ring, ring, id, length);
                assert(ring.has_successor_prefix(ring, id, length));
                self.successor_prefix_survives(from, from, from, at, id, length);
            };
        }
    }

    proof fn first_prefix_persists(self, fixed: nat, from: nat)
        requires self.live_successors_fixed_from(fixed), fixed <= from,
        ensures self.successor_prefixes_from(fixed, from, 1),
    {
        let ring = self.trace(fixed);
        assert forall |t: nat, id: HostID| from <= t && #[trigger] self.trace(t).is_member(id)
            implies self.trace(t).has_successor_prefix(ring, id, 1) by {
            self.same_membership_at(fixed, fixed, t);
            self.fixed_neighbors_at(fixed, t, id);
            self.live_first_is_best(fixed, id);
            ring.first_descendant_is_best_successor(id);
        };
    }

    proof fn snapshot_with_correct_prefixes_is_ideal(self, fixed: nat, tails: nat, at: nat)
        requires
            self.is_valid(), self.invariant_preservation_assumptions(),
            self.membership_stable_from(fixed), fixed <= tails <= at,
            self.successor_prefixes_from(fixed, tails, R as nat),
            forall |t: nat, id: HostID| fixed <= t && #[trigger] self.trace(t).is_member(id)
                ==> self.trace(t).has_correct_neighbors(id),
        ensures self.trace(at).is_ideal(),
    {
        self.same_membership_at(fixed, fixed, at);
        self.invariant_holds_at(at);
        let state = self.trace(at);
        let ring = self.trace(fixed);
        state.well_formed_hosts_have_fixed_successor_lengths();
        assert forall |id: HostID| state.is_member(id) implies
            #[trigger] state.has_successor_prefix(ring, id, R as nat) by {};
        assert forall |id: HostID| state.is_member(id) implies
            #[trigger] state.has_correct_neighbors(id) by {};
        state.full_successor_prefixes_are_ideal(ring);
    }

}

impl SpecState {
    proof fn ideal_list_is_successor_copy(self, id: HostID)
        requires self.is_ideal(), self.is_member(id),
        ensures ({
            let list = self.host_states.index(id).successors();
            let successor = list[0];
            let copied = self.host_states.index(successor).successors();
            self.is_member(successor) && copied.len() == R
                && list == seq![successor] + copied.take((R - 1) as int)
        }),
    {
        hide(SpecState::is_ideal);
        hide(SpecState::has_correct_neighbors);

        let list = self.host_states.index(id).successors();
        let successor = list[0];
        let copied = self.host_states.index(successor).successors();
        assert(list.len() == R && self.is_member(successor) && list[1..] == copied[..R - 1]) by {
            reveal(SpecState::is_ideal);
            assert(list.len() == R);
            list.lemma_index_contains(0);
        };
        assert(copied.len() == R) by {
            reveal(SpecState::is_ideal);
        };
        reconstruct_successor_copy(list, copied);
    }
}

proof fn reconstruct_successor_copy(list: Seq<HostID>, copied: Seq<HostID>)
    requires list.len() == R, copied.len() == R, list[1..] == copied[..R - 1],
    ensures list == seq![list[0]] + copied.take((R - 1) as int),
{
    broadcast use vstd::seq::group_seq_axioms;
    assert(copied.take((R - 1) as int) =~= copied[..R - 1]);
    let reconstructed = seq![list[0]] + copied.take((R - 1) as int);
    assert forall |i: int| 0 <= i < list.len() implies #[trigger] reconstructed[i] == list[i] by {
        if i > 0 {
            assert(list[1..][i - 1] == list[i]);
        }
    };
    assert(reconstructed =~= list);
}

impl MaintenanceRounds {
    proof fn repair_successor_prefixes(
        self, exec: SpecExecution, start: nat, rounds: nat, first: nat, through: nat, fixed: nat,
    )
        requires
            self.certifies(start, rounds), first <= through <= rounds, through - first < R,
            exec.is_valid(), exec.invariant_preservation_assumptions(), exec.live_successors_fixed_from(fixed),
            fixed <= self.boundaries[first as int],
            forall |t: nat| t <= self.trace.actions.len() ==> #[trigger] exec.trace(t) == self.trace.states[t as int],
            forall |t: nat| t < self.trace.actions.len() ==> #[trigger] (exec.actions)(t) == self.trace.actions[t as int],
        ensures exec.successor_prefixes_from(fixed, self.boundaries[through as int], (through - first + 1) as nat),
        decreases through - first,
    {
        let ring = exec.trace(fixed);
        let end = self.boundaries[through as int];
        let length = (through - first + 1) as nat;
        self.boundaries_ordered(start, rounds, first, through);
        if first == through {
            exec.first_prefix_persists(fixed, end);
        } else {
            let prev = (through - 1) as nat;
            let from = self.boundaries[prev as int];
            self.repair_successor_prefixes(exec, start, rounds, first, prev, fixed);
            self.boundaries_ordered(start, rounds, first, prev);
            assert(self.covers_round(prev as int));
            exec.same_membership_at(fixed, fixed, from);
            exec.same_membership_at(fixed, fixed, end);
            assert(exec.trace(end) == self.trace.states[end as int]);
            assert(exec.trace(end).members_idle());
            assert forall |t: nat, id: HostID| end <= t && #[trigger] exec.trace(t).is_member(id)
                implies exec.trace(t).has_successor_prefix(ring, id, length) by {
                exec.same_membership_at(fixed, fixed, t);
                assert(exec.trace(from).is_member(id));
                assert(ring.is_member(id));
                assert(exec.trace(end).is_member(id));
                let at = self.start_in_round(exec, prev as int, id);
                exec.trace(end).host_states.index(id).idle_has_no_pending_queries();
                let refreshed = exec.completed_refresh_extends_prefix(fixed, from, at, end, id, length);
                exec.successor_prefix_survives(fixed, from, refreshed, t, id, length);
            };
        }
    }

    /// The conservative bound includes head repair, one quiet neighbor round,
    /// and a fresh pass for each remaining successor-list entry.
    pub(crate) proof fn converges(self, stable: nat, rounds: nat)
        requires
            self.certifies(stable, rounds),
            rounds >= repair_round_bound(self.trace.states[stable as int].host_states.dom().len()),
        ensures self.trace.states.last().is_ideal(),
            self.ideal_from_boundary(repair_round_bound(self.trace.states[stable as int].host_states.dom().len()), rounds),
    {
        broadcast use vstd::seq::group_seq_axioms;
        broadcast use vstd::set::group_set_lemmas;
        let end = self.trace.actions.len();
        let exec = self.trace.stutter_after(stable);
        let heads = (R - 1) as nat;
        let head_time = self.boundaries[heads as int];
        self.repair_live_heads(exec, stable, rounds, heads);
        exec.serial_rectifications_install_live(self.trace, stable);
        assert(exec.live_rectify_installations_from(head_time));
        let live_state = exec.trace(head_time);
        let members = live_state.host_states.dom().filter(|id: HostID| live_state.is_member(id));
        let registered = self.trace.states[stable as int].host_states.dom();
        assert forall |id: HostID| #[trigger] members.contains(id) == live_state.is_member(id) by {};
        exec.same_membership_at(stable, stable, head_time);
        assert(members.subset_of(registered));
        lemma_len_subset(members, registered);
        total_rank_bounded(live_state, members, members);
        let rank_budget = registered.len() * (2 * registered.len() + 1);
        vstd::arithmetic::mul::lemma_mul_upper_bound(
            members.len() as int, registered.len() as int,
            2 * members.len() as int + 1, 2 * registered.len() as int + 1,
        );
        let neighbor_end = heads + rank_budget + 1;
        let witness = self.find_quiet_round(exec, stable, heads, neighbor_end, rounds, members);
        assert(witness.is_some());
        let quiet = witness.unwrap();
        let fixed = self.boundaries[quiet as int];
        self.correct_at_quiet_round(exec, stable, heads, quiet, rounds);
        self.boundaries_ordered(stable, rounds, heads, quiet);
        exec.correct_neighbors_persist(stable, head_time, fixed, members);
        self.boundaries_ordered(stable, rounds, quiet, neighbor_end);
        let tails = neighbor_end + R - 1;
        self.repair_successor_prefixes(exec, stable, rounds, neighbor_end, tails as nat, fixed);
        self.boundaries_ordered(stable, rounds, neighbor_end, tails as nat);
        assert(self.boundaries[tails as int] <= self.trace.actions.len());
        exec.snapshot_with_correct_prefixes_is_ideal(fixed, self.boundaries[tails as int], end);
        assert forall |round: int| tails <= round <= rounds implies
            #[trigger] self.trace.states[self.boundaries[round] as int].is_ideal() by {
            self.boundaries_ordered(stable, rounds, tails as nat, round as nat);
            let at = self.boundaries[round];
            exec.snapshot_with_correct_prefixes_is_ideal(fixed, self.boundaries[tails as int], at);
        };
    }


}

impl FiniteExecution {
    pub(crate) proof fn ideal_survives_serial_round(self, from: nat)
        requires
            self.is_valid(), from <= self.actions.len(),
            self.states[from as int].is_ideal(), self.states[from as int].members_idle(),
            self.stable_between(from, self.actions.len()), self.serial_dispatches(from, self.actions.len()),
        ensures self.states.last().is_ideal(),
    {
        broadcast use vstd::seq::group_seq_axioms;
        broadcast use vstd::set::group_set_lemmas;
        let exec = self.stutter_after(from);
        exec.serial_rectifications_install_live(self, from);
        let initial = exec.trace(from);
        let members = initial.host_states.dom().filter(|id: HostID| initial.is_member(id));
        assert forall |id: HostID| #[trigger] initial.is_member(id) implies initial.has_correct_neighbors(id) by {};
        assert forall |id: HostID| #[trigger] initial.is_member(id) implies
            exists |index: int| #[trigger] initial.is_best_succ(id, index) && index <= 0 by {
            assert(initial.is_member(initial.neighbors(id).0));
            assert(initial.is_best_succ(id, 0));
        };
        exec.correct_neighbors_persist(from, from, from, members);
        exec.ideal_prefixes_persist(from, R as nat);
        exec.snapshot_with_correct_prefixes_is_ideal(from, from, self.actions.len());
    }
}
}
