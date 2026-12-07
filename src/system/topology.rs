use super::SpecState;
use crate::hosts::R;
use crate::ring::{between, clockwise_order, clockwise_rank, unskipped_arc_advances, HostID};
use vstd::prelude::*;

verus! {

impl SpecState {
    pub(super) open spec fn reciprocal_best_successors(self) -> bool {
        forall |member: HostID| self.is_member(member) ==>
            (#[trigger] self.best_succ(member) matches Some(successor)
                && self.host_states.index(successor).predecessor() == member)
    }

    pub(super) proof fn descendant_after_first(self, member: HostID, successor: HostID, remaining: nat)
        requires self.best_succ(member) == Some(successor),
        ensures self.best_descendant(member, remaining + 1) == self.best_descendant(successor, remaining),
    {
        reveal(SpecState::best_descendant);
    }

    proof fn return_witness_puts_member_on_ring(self, member: HostID, period: nat)
        requires self.is_member(member), period > 0, self.best_descendant(member, period) == Some(member),
        ensures self.is_ring_member(member),
    {
        reveal(SpecState::is_ring_member);
    }

    pub(super) proof fn ring_predecessor(self, member: HostID) -> (incoming: (HostID, nat))
        requires self.one_live_successor(), self.is_ring_member(member),
        ensures
            self.is_member(incoming.0), self.best_succ(incoming.0) == Some(member),
            self.best_descendant(member, incoming.1) == Some(incoming.0),
    {
        reveal(SpecState::is_ring_member);
        reveal_with_fuel(SpecState::best_descendant, 2);
        let period = choose |period: nat| period > 0 && self.best_descendant(member, period) == Some(member);
        let prior = (period - 1) as nat;
        let predecessor = self.live_descendant(member, prior);
        self.descendant_composes(member, prior, 1, predecessor);
        self.best_successor_is_live(predecessor);
        assert(self.best_descendant(self.best_succ(predecessor).unwrap(), 0)
            == self.best_succ(predecessor));
        assert(self.best_descendant(predecessor, 1) == self.best_succ(predecessor));
        (predecessor, prior)
    }

    // Work backward along a walk into the ring. Reciprocity gives every ring node just one incoming edge.
    proof fn reciprocal_walk_into_ring(self, member: HostID, ring_member: HostID, steps: nat)
        requires
            self.one_live_successor(), self.reciprocal_best_successors(),
            self.is_member(member), self.is_ring_member(ring_member),
            self.best_descendant(member, steps) == Some(ring_member),
        ensures self.is_ring_member(member),
        decreases steps,
    {
        if steps > 0 {
            self.best_successor_is_live(member);
            let successor = self.best_succ(member).unwrap();
            let remaining = (steps - 1) as nat;
            self.descendant_after_first(member, successor, remaining);
            self.reciprocal_walk_into_ring(successor, ring_member, remaining);
            let (predecessor, prior) = self.ring_predecessor(successor);
            assert(self.host_states.index(successor).predecessor() == predecessor);
            assert(self.host_states.index(successor).predecessor() == member);
            assert(predecessor == member);
            self.descendant_after_first(member, successor, prior);
            self.return_witness_puts_member_on_ring(member, prior + 1);
        } else {
            reveal(SpecState::best_descendant);
            assert(member == ring_member);
        }
    }

    pub(super) proof fn reciprocity_puts_all_members_on_ring(self)
        requires self.invariant(), self.fixed_successor_lengths(), self.reciprocal_best_successors(),
        ensures forall |member: HostID| self.is_member(member) ==> #[trigger] self.is_ring_member(member),
    {
        let principal = self.principal_outside(Set::empty());
        self.principal_is_on_ring(principal);
        assert forall |member: HostID| self.is_member(member) implies #[trigger] self.is_ring_member(member) by {
            let steps = self.reaches_principal(member, principal);
            self.reciprocal_walk_into_ring(member, principal, steps);
        };
    }

    pub(super) proof fn ordered_edge_skips_no_ring_member(self, member: HostID, successor: HostID, other: HostID)
        requires
            self.ordered_ring(), self.is_ring_member(member), self.is_ring_member(other),
            self.best_succ(member) == Some(successor),
        ensures !between(member, other, successor),
    {
        reveal(SpecState::ordered_ring);
    }

    pub(super) proof fn first_live_successor_at_or_before(self, member: HostID, live_index: int)
        -> (index: int)
        requires
            self.is_member(member),
            0 <= live_index < self.host_states.index(member).successors().len(),
            self.is_member(self.host_states.index(member).successors()[live_index]),
        ensures
            self.is_best_succ(member, index),
            index <= live_index,
        decreases live_index,
    {
        if !self.is_best_succ(member, live_index) {
            let successors = self.host_states.index(member).successors();
            let earlier = choose |i: int| 0 <= i < live_index
                && self.is_member(#[trigger] successors[i]);
            self.first_live_successor_at_or_before(member, earlier)
        } else {
            live_index
        }
    }

    pub(super) proof fn best_successor_is_live(self, member: HostID) -> (index: int)
        requires
            self.one_live_successor(),
            self.is_member(member),
        ensures
            self.is_best_succ(member, index),
            self.best_succ(member) == Some(self.host_states.index(member).successors()[index]),
            self.host_states.index(member).successors().len() == R ==> 0 <= index < R,
    {
        broadcast use vstd::seq::group_seq_axioms;

        let successors = self.host_states.index(member).successors();
        let live = choose |id: HostID| successors.contains(id) && self.is_member(id);
        let live_index = choose |i: int| 0 <= i < successors.len() && successors[i] == live;
        let index = self.first_live_successor_at_or_before(member, live_index);
        let best = choose |i: int| self.is_best_succ(member, i);
        assert(index == best);
        index
    }

    proof fn best_successor_does_not_skip(self, member: HostID, principal: HostID)
        requires
            self.one_live_successor(),
            self.is_member(member),
            self.is_principal(principal),
        ensures
            self.best_succ(member) matches Some(succ)
                && self.is_member(succ) && !between(member, principal, succ),
    {
        broadcast use vstd::seq::group_seq_axioms;

        let index = self.best_successor_is_live(member);
        let successors = self.host_states.index(member).successors();
        let extended = self.extended_successor_list(member);
        assert forall |i: int| 0 < i < index + 1 implies #[trigger] extended[i] != principal by {
            assert(extended[i] == successors[i - 1]);
        }
        self.principal_not_skipped_by_prefix(member, principal, index + 1);
    }

    proof fn descendant_composes(self, start: HostID, first: nat, second: nat, middle: HostID)
        requires
            self.best_descendant(start, first) == Some(middle),
        ensures
            self.best_descendant(start, first + second) == self.best_descendant(middle, second),
        decreases first,
    {
        reveal_with_fuel(SpecState::best_descendant, 2);
        if first > 0 {
            assert(self.best_succ(start).is_some());
            self.descendant_composes(self.best_succ(start).unwrap(), (first - 1) as nat, second, middle);
        }
    }

    proof fn live_descendant(self, start: HostID, steps: nat) -> (end: HostID)
        requires
            self.one_live_successor(),
            self.is_member(start),
        ensures
            self.best_descendant(start, steps) == Some(end),
            self.is_member(end),
        decreases steps,
    {
        reveal_with_fuel(SpecState::best_descendant, 2);
        if steps == 0 {
            start
        } else {
            self.best_successor_is_live(start);
            self.live_descendant(self.best_succ(start).unwrap(), (steps - 1) as nat)
        }
    }

    /// Every best-successor walk reaches every principal. Until it reaches the
    /// chosen principal, its rank in the identifier order cut there increases.
    proof fn reaches_principal(self, start: HostID, principal: HostID) -> (steps: nat)
        requires
            self.one_live_successor(),
            self.is_member(start),
            self.is_principal(principal),
        ensures
            self.best_descendant(start, steps) == Some(principal),
        decreases 0x1_0000_0000_0000_0000 - clockwise_rank(principal, start),
    {
        reveal_with_fuel(SpecState::best_descendant, 2);
        if start == principal {
            0
        } else {
            self.best_successor_does_not_skip(start, principal);
            let succ = self.best_succ(start).unwrap();
            if succ == principal {
                1
            } else {
                unskipped_arc_advances(principal, start, succ);
                let remaining = self.reaches_principal(succ, principal);
                remaining + 1
            }
        }
    }

    proof fn principal_is_on_ring(self, principal: HostID) -> (period: nat)
        requires
            self.one_live_successor(),
            self.is_principal(principal),
        ensures
            period > 0,
            self.best_descendant(principal, period) == Some(principal),
            self.is_ring_member(principal),
    {
        reveal_with_fuel(SpecState::best_descendant, 2);
        self.best_successor_is_live(principal);
        let remaining = self.reaches_principal(self.best_succ(principal).unwrap(), principal);
        assert(self.best_descendant(principal, remaining + 1) == Some(principal));
        remaining + 1
    }

    /// Finds the first matching step within a finite prefix of a walk.
    proof fn first_visit(self, start: HostID, target: HostID, lower: nat, known: nat) -> (first: nat)
        requires
            lower <= known,
            self.best_descendant(start, known) == Some(target),
        ensures
            lower <= first <= known,
            self.best_descendant(start, first) == Some(target),
            forall |i: nat| lower <= i < first
                ==> #[trigger] self.best_descendant(start, i) != Some(target),
        decreases known,
    {
        if exists |i: nat| lower <= i < known && self.best_descendant(start, i) == Some(target) {
            let earlier = choose |i: nat| lower <= i < known
                && self.best_descendant(start, i) == Some(target);
            self.first_visit(start, target, lower, earlier)
        } else {
            known
        }
    }

    /// A walk starting on a cycle visits only nodes in one traversal of it.
    proof fn visit_within_period(
        self, start: HostID, period: nat, target: HostID, steps: nat,
    ) -> (within: nat)
        requires
            period > 0,
            self.best_descendant(start, period) == Some(start),
            self.best_descendant(start, steps) == Some(target),
        ensures
            within < period,
            self.best_descendant(start, within) == Some(target),
        decreases steps,
    {
        if steps < period {
            steps
        } else {
            self.descendant_composes(start, period, (steps - period) as nat, start);
            self.visit_within_period(start, period, target, (steps - period) as nat)
        }
    }

    proof fn principal_reaches_ring_member(self, principal: HostID, member: HostID) -> (steps: nat)
        requires
            self.one_live_successor(),
            self.is_principal(principal),
            self.is_ring_member(member),
        ensures
            self.best_descendant(principal, steps) == Some(member),
    {
        let cycle = choose |i: nat| i > 0 && self.best_descendant(member, i) == Some(member);
        let to_principal = self.reaches_principal(member, principal);
        let on_cycle = self.visit_within_period(member, cycle, principal, to_principal);
        self.descendant_composes(member, on_cycle, (cycle - on_cycle) as nat, principal);
        (cycle - on_cycle) as nat
    }

    proof fn ranks_increase_before_return(self, principal: HostID, i: nat, j: nat)
        requires
            self.one_live_successor(),
            self.is_principal(principal),
            i < j,
            forall |k: nat| 0 < k <= j
                ==> #[trigger] self.best_descendant(principal, k) != Some(principal),
        ensures
            clockwise_rank(principal, self.best_descendant(principal, i).unwrap())
                < clockwise_rank(principal, self.best_descendant(principal, j).unwrap()),
        decreases j,
    {
        reveal_with_fuel(SpecState::best_descendant, 2);
        let before = self.live_descendant(principal, (j - 1) as nat);
        let current = self.live_descendant(principal, j);
        self.descendant_composes(principal, (j - 1) as nat, 1, before);
        self.best_successor_does_not_skip(before, principal);
        unskipped_arc_advances(principal, before, current);
        if i < j - 1 {
            self.ranks_increase_before_return(principal, i, (j - 1) as nat);
        }
    }

    pub(crate) proof fn invariant_implies_ring_properties(self)
        requires
            self.invariant(),
        ensures
            self.at_least_one_ring(),
            self.at_most_one_ring(),
            self.ordered_ring(),
            self.connected_appendages(),
    {
        broadcast use vstd::set::group_set_lemmas;
        reveal_with_fuel(SpecState::best_descendant, 2);

        let principal = self.principal_outside(Set::empty());
        let cycle = self.principal_is_on_ring(principal);
        let period = self.first_visit(principal, principal, 1, cycle);
        assert(self.at_least_one_ring());

        assert forall |appendage: HostID| #[trigger] self.is_appendage_member(appendage) implies
            exists |steps: nat, ring_member: HostID|
                #[trigger] self.best_descendant(appendage, steps) == Some(ring_member)
                    && #[trigger] self.is_ring_member(ring_member) by {
            self.reaches_principal(appendage, principal);
        }

        assert forall |h: HostID, g: HostID| #[trigger] self.is_ring_member(h)
            && #[trigger] self.is_ring_member(g) implies
            exists |steps: nat| self.best_descendant(g, steps) == Some(h) by {
            let to_principal = self.reaches_principal(g, principal);
            let to_h = self.principal_reaches_ring_member(principal, h);
            self.descendant_composes(g, to_principal, to_h, principal);
        }

        assert forall |h: HostID| #[trigger] self.is_ring_member(h) implies ({
            self.best_succ(h) matches Some(succ)
                && forall |g: HostID| self.is_ring_member(g) ==> !(#[trigger] between(h, g, succ))
        }) by {
            self.best_successor_is_live(h);
            let succ = self.best_succ(h).unwrap();
            let to_h = self.principal_reaches_ring_member(principal, h);
            let i = self.visit_within_period(principal, period, h, to_h);
            self.descendant_composes(principal, i, 1, h);
            assert(self.best_descendant(principal, i + 1) == Some(succ));
            assert forall |g: HostID| self.is_ring_member(g)
                implies !(#[trigger] between(h, g, succ)) by {
                let to_g = self.principal_reaches_ring_member(principal, g);
                let j = self.visit_within_period(principal, period, g, to_g);
                clockwise_order(principal, h, g, succ);
                if i + 1 < period {
                    self.ranks_increase_before_return(principal, i, i + 1);
                    if j < i {
                        self.ranks_increase_before_return(principal, j, i);
                    } else if i + 1 < j {
                        self.ranks_increase_before_return(principal, i + 1, j);
                    }
                } else {
                    assert(succ == principal);
                    if j < i {
                        self.ranks_increase_before_return(principal, j, i);
                    }
                    assert(h != principal || period == 1);
                    if period == 1 {
                        assert(j == 0);
                    }
                }
            }
        }
    }
}

}
