//! Snapshot finger routing for the in-memory driver.
//!
//! A router caches one complete finger table per live member of an ideal
//! snapshot. Routing uses the highest cached finger that strictly precedes the
//! key and falls back to the first successor. The successor-only walk both
//! builds the tables and serves as the reference result: on an ideal snapshot
//! the two walks return the same unique key owner.

use super::LocalDriver;
#[cfg(verus_keep_ghost)]
use crate::ring::{between, clockwise_order, clockwise_rank, unskipped_arc_advances};
use crate::ring::{between_exec, HostID, M};
use crate::system::SpecState;
use std::collections::HashMap;
use vstd::prelude::*;

pub(super) type FingerTables = HashMap<u64, Vec<HostID>>;

verus! {

/// Complete, member-indexed finger tables for one ideal snapshot.
pub(super) closed spec fn valid_tables(state: SpecState, tables: Map<u64, Vec<HostID>>) -> bool {
    (forall |member: HostID| #[trigger] state.is_member(member) ==> tables.contains_key(member.value))
        && (forall |raw: u64| #[trigger] tables.contains_key(raw) ==> {
            let member = HostID { value: raw };
            state.is_member(member) && valid_table(state, member, tables.index(raw)@)
        })
}

/// Entry i is owned by the first live member at or after finger start i.
spec fn valid_table(state: SpecState, member: HostID, entries: Seq<HostID>) -> bool {
    entries.len() == M
        && forall |i: int| 0 <= i < entries.len() ==>
            state.is_key_owner(member.finger_start(i as nat), #[trigger] entries[i])
}

/// Caches the tables and borrows the ideal driver snapshot they describe.
pub(crate) struct SnapshotRouter<'a> {
    driver: &'a LocalDriver,
    tables: FingerTables,
}

impl LocalDriver {
    /// Builds a complete finger cache once for repeated queries on this snapshot.
    pub(crate) fn snapshot_router(&self) -> (router: SnapshotRouter<'_>)
        requires self.model().is_ideal(), self.has_valid_registered_keys(),
        ensures router.valid(), router.driver() == self,
    {
        broadcast use Set::lemma_map_by_contains;
        let keys = self.registered_keys();
        let ghost state = self.model();
        let mut tables: FingerTables = HashMap::new();
        let mut index = 0;
        while index < keys.len()
            invariant
                state == self.model(),
                state.is_ideal(),
                self.has_valid_registered_keys(),
                index <= keys@.len(),
                forall |member: HostID| #[trigger] state.host_states.contains_key(member)
                    == keys@.contains(member.value),
                forall |i: int| 0 <= i < index && state.is_member(HostID { value: keys@[i] })
                    ==> tables@.contains_key(#[trigger] keys@[i]),
                forall |raw: u64| #[trigger] tables@.contains_key(raw) ==> {
                    let member = HostID { value: raw };
                    state.is_member(member) && valid_table(state, member, tables@.index(raw)@)
                },
            decreases keys@.len() - index,
        {
            let raw = keys[index];
            let ghost id = HostID { value: raw };
            let ghost before = tables@;
            if let Some(host) = self.hosts.get(&raw) {
                if host.is_live {
                    let member = HostID::new(raw);
                    proof {
                        assert(state.is_member(id));
                        assert(state.host_states.contains_key(id));
                        assert(self.model().host_states.contains_key(HostID { value: raw }));
                        assert(HostID { value: raw }.well_formed());
                        assert(raw < (1u64 << M));
                        assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
                        HostID::from_in_range(raw);
                        assert(member.value == raw);
                        assert(member == id);
                    }
                    let entries = self.build_finger_table(member);
                    tables.insert(raw, entries);
                }
            }
            proof {
                broadcast use Set::lemma_map_by_contains;
                broadcast use vstd::map::group_map_lemmas;
                assert forall |i: int| 0 <= i < index + 1 && state.is_member(HostID { value: keys@[i] })
                    implies tables@.contains_key(#[trigger] keys@[i]) by {
                    if i == index {
                        assert(keys@[i] == raw);
                    } else {
                        assert(before.contains_key(keys@[i]));
                    }
                }
            }
            index += 1;
        }
        proof {
            assert forall |member: HostID| #[trigger] state.is_member(member)
                implies tables@.contains_key(member.value) by {
                let i = choose |i: int| 0 <= i < keys@.len() && keys@[i] == member.value;
                assert(HostID { value: keys@[i] } == member);
            }
        }
        SnapshotRouter { driver: self, tables }
    }

    fn build_finger_table(&self, member: HostID) -> (entries: Vec<HostID>)
        requires self.model().is_ideal(), self.model().is_member(member),
        ensures valid_table(self.model(), member, entries@),
    {
        broadcast use vstd::seq::group_seq_axioms;
        let mut entries = Vec::new();
        let mut index = 0;
        while index < M
            invariant
                index <= M,
                entries@.len() == index,
                self.model().is_ideal(),
                self.model().is_member(member),
                forall |i: int| 0 <= i < index ==>
                    self.model().is_key_owner(member.finger_start(i as nat), #[trigger] entries@[i]),
            decreases M - index,
        {
            let target = member.finger_start_exec(index);
            let owner = self.lookup(member, target).unwrap();
            entries.push(owner);
            index += 1;
        }
        entries
    }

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

    /// Walks the ring, optionally using cached fingers at each hop.
    ///
    /// Progress: every continuation strictly increases the clockwise rank from
    /// the key. Termination: it visits a fresh registered position each hop and
    /// the remaining budget decreases, so it performs at most one hop per host.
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
                }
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

impl<'a> SnapshotRouter<'a> {
    pub(crate) closed spec fn valid(&self) -> bool {
        self.driver.model().is_ideal() && valid_tables(self.driver.model(), self.tables@)
    }

    pub(crate) closed spec fn driver(&self) -> &'a LocalDriver {
        self.driver
    }

    /// Uses cached fingers at each hop and the immediate successor when needed.
    /// The result is the unique key owner, so it equals the successor walk.
    pub(crate) fn lookup(&self, start: HostID, key: HostID) -> (owner: Option<HostID>)
        requires self.valid(),
        ensures
            owner.is_some() == self.driver().model().is_member(start),
            owner.is_some() ==> self.driver().model().is_key_owner(key, owner.unwrap()),
            owner.is_some() ==> (forall |position: HostID|
                #[trigger] self.driver().model().is_key_owner(key, position)
                    ==> position == owner.unwrap()),
    {
        match self.route(start, key) {
            Some((owner, _)) => {
                proof {
                    let state = self.driver().model();
                    assert forall |position: HostID| #[trigger] state.is_key_owner(key, position)
                        implies position == owner by {
                        state.key_owner_is_unique(key, owner, position);
                    }
                }
                Some(owner)
            }
            None => None,
        }
    }

    fn route(&self, start: HostID, key: HostID) -> (result: Option<(HostID, usize)>)
        requires self.valid(),
        ensures
            result.is_some() == self.driver().model().is_member(start),
            result.is_some() ==> self.driver().model().is_key_owner(key, result.unwrap().0),
    {
        self.driver.route(start, key, Some(&self.tables))
    }
}

/// Scan in descending index order and return the first usable entry.
pub(super) fn highest_preceding_finger(
    tables: &FingerTables, member: HostID, key: HostID, Ghost(state): Ghost<SpecState>,
) -> (finger: Option<HostID>)
    requires
        valid_tables(state, tables@),
        state.is_member(member),
    ensures
        finger.is_some() ==> state.is_member(finger.unwrap()) && between(member, finger.unwrap(), key),
        (forall |i: int| 0 <= i < M
            && #[trigger] between(member, tables@.index(member.value)@[i], key) ==>
                finger.is_some()),
        finger.is_some() ==> (exists |i: int| 0 <= i < M
            && #[trigger] tables@.index(member.value)@[i] == finger.unwrap()
            && (forall |j: int| i < j < M
                ==> !#[trigger] between(member, tables@.index(member.value)@[j], key))),
{
    let entries = tables.get(&member.value).unwrap();
    let mut index = entries.len();
    while index > 0
        invariant
            valid_table(state, member, entries@),
            *entries == tables@.index(member.value),
            index <= M,
            forall |i: int| index <= i < M ==> !#[trigger] between(member, entries@[i], key),
        decreases index,
    {
        index -= 1;
        let candidate = entries[index];
        if between_exec(member, candidate, key) {
            assert(state.is_key_owner(member.finger_start(index as nat), candidate));
            assert(exists |i: int| 0 <= i < M
                && #[trigger] tables@.index(member.value)@[i] == candidate
                && (forall |j: int| i < j < M
                    ==> !#[trigger] between(member, tables@.index(member.value)@[j], key)));
            return Some(candidate);
        }
    }
    None
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::implementation::HostState;

    #[test]
    fn cached_fingers_reduce_hops_across_wraparound_to_an_exact_key() {
        let modulus = 1u64 << M;
        let positions: Vec<HostID> = (modulus - 16..modulus)
            .chain(0..112)
            .map(HostID::new)
            .collect();
        let hosts = positions
            .iter()
            .enumerate()
            .map(|(i, &member)| {
                let successors = [1, 2, 3].map(|step| positions[(i + step) % positions.len()]);
                let predecessor = positions[(i + positions.len() - 1) % positions.len()];
                (
                    member.value,
                    HostState::new(member, successors, predecessor),
                )
            })
            .collect();
        let driver = LocalDriver::new(hosts);
        let router = driver.snapshot_router();

        // Check all cached owners against sorted positions, independently of the walk.
        let sorted: Vec<u64> = (0..112).chain(modulus - 16..modulus).collect();
        assert_eq!(router.tables.len(), positions.len());
        for member in &positions {
            let entries = &router.tables[&member.value];
            assert_eq!(entries.len(), M as usize);
            for (i, owner) in entries.iter().enumerate() {
                let target = (member.value + (1u64 << i)) % modulus;
                let first_at_or_after = sorted.partition_point(|position| *position < target);
                assert_eq!(owner.value, sorted[first_at_or_after % sorted.len()]);
            }
        }

        let start = positions[0];
        let key = HostID::new(95);
        let successor_result = driver
            .route(start, key, None)
            .map(|(owner, hops)| (owner.value, hops));
        let finger_result = router
            .route(start, key)
            .map(|(owner, hops)| (owner.value, hops));
        assert_eq!(successor_result, Some((95, 111)));
        assert_eq!(finger_result, Some((95, 6)));
        assert_eq!(router.lookup(start, key).map(|owner| owner.value), Some(95));

        let adjacent = positions[1];
        assert_eq!(
            router
                .route(start, adjacent)
                .map(|(owner, hops)| (owner.value, hops)),
            Some((adjacent.value, 1)),
        );
        assert_eq!(
            router
                .route(start, start)
                .map(|(owner, hops)| (owner.value, hops)),
            Some((start.value, 0)),
        );
    }

    #[test]
    fn highest_index_finger_routes_across_a_sparse_ring() {
        let modulus = 1u64 << M;
        let half = modulus / 2;
        let ids = [1, half - 5, half - 3, half + 1, modulus - 4];
        let hosts = ids
            .iter()
            .enumerate()
            .map(|(index, &value)| {
                let member = HostID::new(value);
                let successors =
                    [1, 2, 3].map(|offset| HostID::new(ids[(index + offset) % ids.len()]));
                let predecessor = HostID::new(ids[(index + ids.len() - 1) % ids.len()]);
                (value, HostState::new(member, successors, predecessor))
            })
            .collect();
        let driver = LocalDriver::new(hosts);
        let router = driver.snapshot_router();
        let start = HostID::new(modulus - 4);
        let key = HostID::new(half - 2);

        assert_eq!(
            router.tables[&start.value][(M - 1) as usize].value,
            half - 3
        );
        assert_eq!(
            router
                .route(start, key)
                .map(|(owner, hops)| (owner.value, hops)),
            Some((half + 1, 2))
        );
        assert_eq!(
            driver
                .route(start, key, None)
                .map(|(owner, hops)| (owner.value, hops)),
            Some((half + 1, 4))
        );
    }

    #[test]
    fn inactive_start_has_no_cached_owner_and_matches_the_successor_walk() {
        let modulus = 1u64 << M;
        let ids = [4u64, 11, 25, 84, modulus - 10];
        let mut hosts = HashMap::new();
        for (i, &value) in ids.iter().enumerate() {
            let successors = [1, 2, 3].map(|offset| HostID::new(ids[(i + offset) % ids.len()]));
            let predecessor = HostID::new(ids[(i + ids.len() - 1) % ids.len()]);
            hosts.insert(
                value,
                HostState::new(HostID::new(value), successors, predecessor),
            );
        }
        hosts.insert(14, HostState::inactive(HostID::new(14)));
        let driver = LocalDriver::new(hosts);
        let router = driver.snapshot_router();

        for start in ids.map(HostID::new) {
            for key in [4u64, 12, 14, 0, modulus - 1, modulus - 10] {
                assert_eq!(
                    router
                        .lookup(start, HostID::new(key))
                        .map(|owner| owner.value),
                    driver
                        .lookup(start, HostID::new(key))
                        .map(|owner| owner.value),
                );
            }
        }
        for start in [14, 15].map(HostID::new) {
            assert!(router.lookup(start, HostID::new(4)).is_none());
            assert!(driver.lookup(start, HostID::new(4)).is_none());
        }
    }
}
