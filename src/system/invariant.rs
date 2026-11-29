use super::SpecState;
use crate::{
    hosts::{between, HostID, HostState, RingPosition, R},
    system::SpecExecution,
};
use vstd::prelude::*;

verus! {

/// Tests whether the clockwise arc skips a position. In Zave's ordering,
/// equal endpoints make a full turn that skips every other position.
spec fn skips(start: RingPosition, candidate: RingPosition, end: RingPosition) -> bool {
    between(start, candidate, end) || (start == end && candidate != start)
}

impl SpecState {
    spec fn is_member(self, id: HostID) -> bool {
        self.host_states.contains_key(id) && self.host_states.index(id).is_live()
    }

    /// Every member has a live entry in its successor list.
    spec fn one_live_successor(self) -> bool {
        forall |member: HostID| #[trigger] self.is_member(member) ==> {
            let successors = self.host_states.index(member).successors();
            exists |successor: HostID| #[trigger] successors.contains(successor)
                && self.is_member(successor)
        }
    }

    /// A principal is a member skipped by no adjacent pair in any member's
    /// extended successor list.
    spec fn is_principal(self, candidate: HostID) -> bool {
        self.is_member(candidate)
            && forall |member: HostID| #[trigger] self.is_member(member) ==> {
                let extended = seq![member] + self.host_states.index(member).successors();
                forall |i: int| 0 <= i && i + 1 < extended.len() ==> !(#[trigger] skips(
                    extended[i].position(),
                    candidate.position(),
                    extended[i + 1].position(),
                ))
            }
    }

    /// At least R + 1 principal positions exist. Each position counts once.
    spec fn sufficient_principals(self) -> bool {
        let principals = self.host_states.dom().filter(|id: HostID| self.is_principal(id));
        principals.map(|id: HostID| id.position()).len() >= R + 1
    }

    /// Zave's Chord invariant (Sections IV and VI-B).
    pub(super) closed spec fn invariant(self) -> bool {
        self.one_live_successor() && self.sufficient_principals()
    }

    pub closed spec fn is_ideal(self) -> bool {
        forall |member: HostID| self.is_member(member) ==> {
            let host: HostState = self.host_states.index(member);
            let first_successor_id: HostID = host.successors()[0];
            let predecessor_id: HostID = host.predecessor();
            // All pointers point to live nodes
            forall |s: HostID| #[trigger] host.successors().contains(s) ==> self.is_member(s)
            && self.is_member(predecessor_id)
            // and every first successor is correct
            && forall |p: HostID|
                !(self.is_member(p)
                && #[trigger] between(member.position(), p.position(), first_successor_id.position()))
            // and every predecessor is correct
            && forall |p : HostID|
                !(self.is_member(p)
                && #[trigger] between(predecessor_id.position(), p.position(), member.position()))
            // successor lists overlap correctly
            && host.successors()[1..] == self.host_states.index(first_successor_id).successors()[..R]
        }
    }
}

impl SpecExecution {
    spec fn is_join(self, t: nat) -> bool {
        let before = (self.trace)(t);
        let after = (self.trace)(t + 1);
        exists |id: HostID| !before.is_member(id) && #[trigger] after.is_member(id)
    }

    spec fn is_fail(self, t: nat) -> bool {
        let before = (self.trace)(t);
        let after = (self.trace)(t + 1);
        exists |id: HostID| #[trigger] before.is_member(id) && !after.is_member(id)
    }

    spec fn membership_stable_from(self, start: nat) -> bool {
        forall |t: nat| start <= t ==> !#[trigger] self.is_join(t) && !self.is_fail(t)
    }

    spec fn ideal_from(self, start: nat) -> bool {
        forall |t: nat| start <= t ==> #[trigger] (self.trace)(t).is_ideal()
    }
}

pub closed spec fn eventually_ideal() -> bool {
    forall |spec_execution: SpecExecution, k: nat| {
        spec_execution.is_valid() && #[trigger] spec_execution.membership_stable_from(k)
            ==> exists |t: nat| #[trigger] spec_execution.ideal_from(t)
    }
}

}
