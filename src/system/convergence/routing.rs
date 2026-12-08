//! Key ownership and routing lemmas for a ring snapshot.

use super::SpecState;
use crate::ring::{between, clockwise_order, clockwise_rank, HostID};
use vstd::prelude::*;

verus! {

impl SpecState {
    /// The first live member in the clockwise order starting at the key.
    pub(crate) open spec fn is_key_owner(self, key: HostID, owner: HostID) -> bool {
        self.is_member(owner)
            && (forall |member: HostID| #[trigger] self.is_member(member)
                ==> clockwise_rank(key, owner) <= clockwise_rank(key, member))
    }

    /// The owner of a key is unique when it exists.
    pub(crate) proof fn key_owner_is_unique(self, key: HostID, a: HostID, b: HostID)
        requires self.is_key_owner(key, a), self.is_key_owner(key, b),
        ensures a == b,
    {
        assert(clockwise_rank(key, a) == clockwise_rank(key, b));
    }

    pub(crate) open spec fn first_successor(self, member: HostID) -> HostID {
        self.host_states.index(member).successors()[0]
    }

    /// The first successor is live and no live member lies strictly before it.
    pub(crate) open spec fn is_immediate_successor(
        self, member: HostID, successor: HostID,
    ) -> bool {
        self.is_member(successor)
            && (forall |other: HostID| #[trigger] between(member, other, successor)
                ==> !self.is_member(other))
    }

    /// Zero clockwise distance is minimal.
    pub(crate) proof fn exact_member_owns_key(self, key: HostID)
        requires self.is_member(key),
        ensures self.is_key_owner(key, key),
    {
    }

    /// The successor owns keys in the clockwise interval (member, successor].
    pub(crate) proof fn successor_owns_keys_on_edge(
        self, member: HostID, successor: HostID, key: HostID,
    )
        requires
            self.is_immediate_successor(member, successor),
            key != member,
            key == successor || between(member, key, successor),
        ensures self.is_key_owner(key, successor),
    {
        if key == successor {
            self.exact_member_owns_key(key);
        } else {
            clockwise_order(key, member, key, successor);
            assert(clockwise_rank(key, successor) <= clockwise_rank(key, member));
            assert forall |other: HostID| #[trigger] self.is_member(other) implies
                clockwise_rank(key, successor) <= clockwise_rank(key, other) by {
                if clockwise_rank(key, other) < clockwise_rank(key, successor) {
                    clockwise_order(key, member, other, successor);
                    assert(between(member, other, successor));
                }
            };
        }
    }
}

} // verus!
