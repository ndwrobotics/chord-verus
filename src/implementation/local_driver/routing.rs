//! Read-only successor routing in the in-memory driver.

use super::LocalDriver;
use crate::ring::{between_exec, HostID};
#[cfg(verus_keep_ghost)]
use crate::ring::{clockwise_rank, unskipped_arc_advances};
use vstd::prelude::*;

verus! {

impl LocalDriver {
    /// Returns the first successor pointer stored at a live member.
    pub(crate) fn live_first_successor(&self, member: HostID) -> (result: Option<HostID>)
        ensures
            result.is_some() == self.model().is_member(member),
            result.is_some() ==> result.unwrap() == self.model().first_successor(member),
    {
        match self.host(member) {
            Some(host) if host.is_live => Some(host.successors[0]),
            _ => None,
        }
    }

    /// Resolves a key by walking first successors on an ideal ring.
    /// Examines at most one edge per registered host from a live start.
    /// Returns None if the starting position is absent or inactive.
    pub(crate) fn lookup(&self, start: HostID, key: HostID) -> (owner: Option<HostID>)
        requires self.model().is_ideal(),
        ensures
            owner.is_some() == self.model().is_member(start),
            owner.is_some() ==> self.model().is_key_owner(key, owner.unwrap()),
    {
        let Some(mut successor) = self.live_first_successor(start) else {
            return None;
        };
        let mut member = start;
        let limit = self.hosts.len();
        let mut remaining = limit;
        let ghost state = self.model();
        // Each continuation accounts for one more distinct registered position.
        let ghost mut visited = Set::<u64>::empty().insert(start.value);

        proof {
            broadcast use Set::lemma_map_by_contains;
            broadcast use vstd::set::group_set_lemmas;
            assert(self.hosts@.contains_key(start.value));
            assert(visited.subset_of(self.hosts@.dom()));
        }

        while remaining > 0
            invariant
                state == self.model(),
                state.is_ideal(),
                state.is_member(start),
                state.is_member(member),
                successor == state.first_successor(member),
                limit == self.hosts@.len(),
                visited.subset_of(self.hosts@.dom()),
                visited.len() + remaining == limit + 1,
                remaining > 0,
                forall |value: u64| #[trigger] visited.contains(value) ==>
                    clockwise_rank(key, HostID { value }) <= clockwise_rank(key, member),
            decreases remaining,
        {
            if member.value == key.value {
                proof { state.exact_member_owns_key(key); }
                return Some(member);
            }
            proof { state.ideal_first_successor(member); }
            if successor.value == key.value || between_exec(member, key, successor) {
                proof { state.successor_owns_keys_on_edge(member, successor, key); }
                return Some(successor);
            }

            proof {
                broadcast use Set::lemma_map_by_contains;
                broadcast use vstd::set::group_set_lemmas;
                unskipped_arc_advances(key, member, successor);
                assert(!visited.contains(successor.value));
                assert(self.hosts@.contains_key(successor.value));
                visited = visited.insert(successor.value);
                assert(visited.subset_of(self.hosts@.dom()));
                vstd::set_lib::lemma_len_subset(visited, self.hosts@.dom());
            }
            remaining -= 1;
            member = successor;
            let Some(next) = self.live_first_successor(member) else {
                return None;
            };
            successor = next;
        }
        None
    }
}

} // verus!
