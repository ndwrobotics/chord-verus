//! Read-only lookup on the in-memory driver's ideal ring.

mod fingers;

use super::Driver;
use fingers::{FingerTables, highest_preceding_finger};
#[cfg(verus_keep_ghost)]
use fingers::valid_tables;
use crate::ring::{between_exec, HostID};
#[cfg(verus_keep_ghost)]
use crate::ring::{clockwise_order, clockwise_rank, unskipped_arc_advances};
use vstd::prelude::*;

verus! {

impl Driver {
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
        match self.route(start, key, None) {
            Some((owner, _)) => Some(owner),
            None => None,
        }
    }

    // With a cache, every continuation first considers the current member's fingers.
    // Counting the terminal successor edge gives the number of edges traversed.
    fn route(&self, start: HostID, key: HostID, fingers: Option<&FingerTables>)
        -> (result: Option<(HostID, usize)>)
        requires
            self.model().is_ideal(),
            fingers.is_some() ==> valid_tables(self.model(), fingers.unwrap()@),
        ensures
            result.is_some() == self.model().is_member(start),
            result.is_some() ==> self.model().is_key_owner(key, result.unwrap().0),
            result.is_some() ==> result.unwrap().1 <= self.hosts@.len(),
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
                fingers.is_some() ==> valid_tables(state, fingers.unwrap()@),
                successor == state.first_successor(member),
                limit == self.hosts@.len(),
                visited.subset_of(self.hosts@.dom()),
                visited.len() + remaining == limit + 1,
                0 < remaining <= limit,
                forall |value: u64| #[trigger] visited.contains(value) ==>
                    clockwise_rank(key, HostID { value }) <= clockwise_rank(key, member),
            decreases remaining,
        {
            if member.value == key.value {
                proof { state.exact_member_owns_key(key); }
                return Some((member, limit - remaining));
            }
            proof { state.ideal_first_successor(member); }
            if successor.value == key.value || between_exec(member, key, successor) {
                proof { state.successor_owns_keys_on_edge(member, successor, key); }
                return Some((successor, limit - remaining + 1));
            }

            let next = match fingers {
                Some(tables) => {
                    match highest_preceding_finger(tables, member, key, Ghost(state)) {
                        Some(finger) => finger,
                        None => successor,
                    }
                },
                None => successor,
            };
            proof {
                broadcast use Set::lemma_map_by_contains;
                broadcast use vstd::set::group_set_lemmas;
                if next == successor {
                    unskipped_arc_advances(key, member, successor);
                } else {
                    clockwise_order(key, member, next, key);
                }
                assert(clockwise_rank(key, member) < clockwise_rank(key, next));
                assert(!visited.contains(next.value));
                assert(self.hosts@.contains_key(next.value));
                visited = visited.insert(next.value);
                assert(visited.subset_of(self.hosts@.dom()));
                vstd::set_lib::lemma_len_subset(visited, self.hosts@.dom());
            }
            remaining -= 1;
            member = next;
            let Some(next) = self.live_first_successor(member) else {
                return None;
            };
            successor = next;
        }
        None
    }
}

} // verus!
