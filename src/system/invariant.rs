use super::SpecState;
use crate::{
    hosts::R,
    ring::{between, clockwise_order, clockwise_rank, unskipped_arc_advances, HostID},
};
use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;

verus! {

impl SpecState {
    pub(crate) open spec fn has_live_successor_excluding(self, member: HostID, removed: HostID) -> bool {
        let successors = self.host_states.index(member).successors();
        member != removed && self.is_member(member) ==>
            exists |s: HostID| #[trigger] successors.contains(s) && s != removed && self.is_member(s)
    }

    pub(crate) open spec fn list_does_not_skip(self, member: HostID, candidate: HostID, removed: HostID) -> bool {
        let list = self.extended_successor_list(member);
        member != removed && self.is_member(member) ==>
            forall |i: int| 0 <= i && i + 1 < list.len() ==> !#[trigger] between(list[i], candidate, list[i + 1])
    }

    pub(crate) open spec fn is_principal_excluding(self, candidate: HostID, removed: HostID) -> bool {
        candidate != removed && self.is_member(candidate) && forall |member: HostID|
            #[trigger] self.list_does_not_skip(member, candidate, removed)
    }

    pub(crate) open spec fn failure_guard(self, removed: HostID) -> bool {
        (forall |id: HostID| #[trigger] self.has_live_successor_excluding(id, removed))
            && exists |witnesses: Set<HostID>| witnesses.len() >= R + 1
                && (forall |id: HostID| #[trigger] witnesses.contains(id) ==> self.is_principal_excluding(id, removed))
    }

    pub(crate) open spec fn extended_successor_list(self, member: HostID) -> Seq<HostID> {
        seq![member] + self.host_states.index(member).successors()
    }

    pub(super) open spec fn has_live_successor(self, member: HostID) -> bool {
        let successors = self.host_states.index(member).successors();
        exists |successor: HostID| #[trigger] successors.contains(successor)
            && self.is_member(successor)
    }

    /// Every member has a live entry in its successor list.
    pub(super) open spec fn one_live_successor(self) -> bool {
        forall |member: HostID| #[trigger] self.is_member(member) ==> self.has_live_successor(member)
    }

    /// A principal is a member skipped by no adjacent pair in any member's
    /// extended successor list.
    pub(super) open spec fn is_principal(self, candidate: HostID) -> bool {
        self.is_member(candidate)
            && forall |member: HostID| #[trigger] self.is_member(member) ==> {
                let extended = self.extended_successor_list(member);
                forall |i: int| 0 <= i && i + 1 < extended.len() ==> !(#[trigger] between(
                    extended[i],
                    candidate,
                    extended[i + 1],
                ))
            }
    }

    pub(super) open spec fn principals(self) -> Set<HostID> {
        self.host_states.dom().filter(|id: HostID| self.is_principal(id))
    }

    /// At least R + 1 principal positions exist. Each position counts once.
    pub(super) open spec fn sufficient_principals(self) -> bool {
        self.principals().len() >= R + 1
    }

    /// Zave's Chord invariant (Sections IV and VI-B).
    pub(super) open spec fn invariant(self) -> bool {
        self.one_live_successor() && self.sufficient_principals()
    }

    /// NoDuplicates (Zave, Section VI-B). Every live member's extended
    /// successor list has R + 1 distinct ring positions.
    pub(crate) closed spec fn no_duplicates(self) -> bool {
        forall |member: HostID| #[trigger] self.is_member(member) ==> {
            let extended = self.extended_successor_list(member);
            extended.len() == R + 1
                && extended.no_duplicates()
        }
    }

    pub(super) proof fn first_successor_is_not_self(self, member: HostID)
        requires self.no_duplicates(), self.is_member(member),
        ensures self.host_states.index(member).successors()[0] != member,
    {
        broadcast use vstd::seq::group_seq_axioms;

        let extended = self.extended_successor_list(member);
        assert(extended[0] == member);
        assert(extended[1] == self.host_states.index(member).successors()[0]);
    }

    /// OrderedSuccessorLists (Zave, Section VI-B). Every triple of entries
    /// taken in list order satisfies Zave's between relation.
    pub(crate) closed spec fn ordered_successor_lists(self) -> bool {
        forall |member: HostID| #[trigger] self.is_member(member) ==> {
            let extended = self.extended_successor_list(member);
            forall |i: int, j: int, k: int| 0 <= i < j < k < extended.len()
                ==> #[trigger] between(
                    extended[i],
                    extended[j],
                    extended[k],
                )
        }
    }

    /// Zave assumes fixed-length successor lists independently of Invariant.
    pub(super) open spec fn fixed_successor_lengths(self) -> bool {
        forall |member: HostID| #[trigger] self.is_member(member)
            ==> self.host_states.index(member).successors().len() == R
    }

    pub(super) proof fn principal_outside(self, excluded: Set<HostID>) -> (principal: HostID)
        requires
            self.sufficient_principals(),
            excluded.len() <= R,
        ensures
            self.is_principal(principal),
            !excluded.contains(principal),
    {
        broadcast use vstd::set::group_set_lemmas;

        let principals = self.principals();
        if principals.subset_of(excluded) {
            lemma_len_subset(principals, excluded);
            assert(false);
        }
        choose |id: HostID| principals.contains(id) && !excluded.contains(id)
    }

    pub(super) proof fn principal_not_skipped(self, member: HostID, principal: HostID, i: int)
        requires
            self.is_member(member),
            self.is_principal(principal),
            0 <= i && i + 1 < self.extended_successor_list(member).len(),
        ensures
            !between(self.extended_successor_list(member)[i], principal,
                self.extended_successor_list(member)[i + 1]),
    {
    }

    pub(super) proof fn invariant_implies_successor_list_properties(self)
        requires
            self.invariant(),
            self.fixed_successor_lengths(),
        ensures
            self.no_duplicates(),
            self.ordered_successor_lists(),
    {
        broadcast use vstd::seq::group_seq_axioms;

        assert forall |member: HostID| #[trigger] self.is_member(member) implies ({
            let extended = self.extended_successor_list(member);
            extended.len() == R + 1 && extended.no_duplicates()
                && (forall |i: int, j: int, k: int| 0 <= i < j < k < extended.len()
                    ==> #[trigger] between(extended[i], extended[j], extended[k]))
        }) by {
            let successors = self.host_states.index(member).successors();
            let extended = self.extended_successor_list(member);
            successors.to_set_ensures();
            successors.lemma_cardinality_of_set();
            let cut = self.principal_outside(successors.to_set());
            assert forall |i: int, j: int|
                0 <= i < j < extended.len() implies
                    #[trigger] clockwise_rank(cut, extended[i])
                        < #[trigger] clockwise_rank(cut, extended[j]) by {
                self.extended_list_advances(member, cut, i, j);
            }
            assert forall |i: int, j: int, k: int| 0 <= i < j < k < extended.len()
                implies #[trigger] between(extended[i], extended[j], extended[k]) by {
                clockwise_order(cut, extended[i], extended[j], extended[k]);
            }
            assert forall |i: int, j: int| 0 <= i < j < extended.len()
                implies #[trigger] extended[i] != #[trigger] extended[j] by {
                assert(clockwise_rank(cut, extended[i]) < clockwise_rank(cut, extended[j]));
            }
            assert(extended.no_duplicates());
        }
    }

    proof fn extended_list_advances(self, member: HostID, cut: HostID, i: int, j: int)
        requires
            self.is_member(member),
            self.is_principal(cut),
            !self.host_states.index(member).successors().contains(cut),
            0 <= i < j < self.extended_successor_list(member).len(),
        ensures
            clockwise_rank(cut, self.extended_successor_list(member)[i])
                < clockwise_rank(cut, self.extended_successor_list(member)[j]),
        decreases j - i,
    {
        broadcast use vstd::seq::group_seq_axioms;

        let extended = self.extended_successor_list(member);
        let successors = self.host_states.index(member).successors();
        assert(successors.contains(successors[j - 1]));
        self.principal_not_skipped(member, cut, j - 1);
        unskipped_arc_advances(cut, extended[j - 1], extended[j]);
        if i < j - 1 {
            self.extended_list_advances(member, cut, i, j - 1);
        }
    }

    /// Shortening a prefix preserves an unskipped principal if no removed entry is that principal.
    pub(super) proof fn principal_not_skipped_by_prefix(self, member: HostID, cut: HostID, end: int)
        requires
            self.is_member(member),
            self.is_principal(cut),
            0 < end < self.extended_successor_list(member).len(),
            forall |i: int| 0 < i < end ==> #[trigger] self.extended_successor_list(member)[i] != cut,
        ensures
            !between(member, cut, self.extended_successor_list(member)[end]),
        decreases end,
    {
        broadcast use vstd::seq::group_seq_axioms;

        let extended = self.extended_successor_list(member);
        assert(extended[0] == member);
        self.principal_not_skipped(member, cut, end - 1);
        if end > 1 && extended[end] != cut {
            assert(extended[end - 1] != cut);
            self.principal_not_skipped_by_prefix(member, cut, end - 1);
            unskipped_arc_advances(cut, member, extended[end - 1]);
            unskipped_arc_advances(cut, extended[end - 1], extended[end]);
            clockwise_order(cut, member, cut, extended[end]);
        }
    }
}

}
