use super::SpecState;
use crate::hosts::{between, HostID, RingPosition, R};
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
}

}
