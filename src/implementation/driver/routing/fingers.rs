//! Finger tables cached for the lifetime of a shared driver snapshot.

use super::Driver;
use crate::{ring::{between_exec, HostID, M}, system::SpecState};
#[cfg(verus_keep_ghost)]
use crate::ring::between;
use std::collections::HashMap;
use vstd::prelude::*;

pub(super) type FingerTables = HashMap<u64, Vec<HostID>>;

verus! {

/// Owns the tables and borrows the ideal driver they describe.
pub(crate) struct SnapshotRouter<'a> {
    driver: &'a Driver,
    tables: FingerTables,
}

pub(super) closed spec fn valid_tables(state: SpecState, tables: Map<u64, Vec<HostID>>) -> bool {
    (forall |member: HostID| #[trigger] state.is_member(member) ==> tables.contains_key(member.value))
        && (forall |raw: u64| #[trigger] tables.contains_key(raw) ==> {
            let member = HostID { value: raw };
            state.is_member(member) && valid_table(state, member, tables.index(raw)@)
        })
}

spec fn valid_table(state: SpecState, member: HostID, entries: Seq<HostID>) -> bool {
    entries.len() == M
        && forall |i: int| 0 <= i < entries.len() ==>
            state.is_key_owner(member.finger_start(i as nat), #[trigger] entries[i])
}

impl Driver {
    /// Builds a complete finger cache once for repeated queries on this ideal snapshot.
    pub(crate) fn snapshot_router(&self) -> (router: SnapshotRouter<'_>)
        requires self.model().is_ideal(),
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
                    if member.value != raw {
                        // Driver::new accepts raw keys. An out-of-range live key
                        // would violate one of the predecessor's ideal edges.
                        let predecessor = host.predecessor;
                        proof {
                            state.ideal_predecessor(id);
                            assert(state.is_member(predecessor));
                        }
                        let _successor = self.live_first_successor(predecessor).unwrap();
                        proof {
                            use_type_invariant(predecessor);
                            use_type_invariant(_successor);
                            assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
                            if raw < (1u64 << M) {
                                HostID::from_in_range(raw);
                                assert(false);
                            }
                            state.ideal_first_successor(predecessor);
                            if predecessor.value < _successor.value {
                                assert(between(predecessor, _successor, id));
                            } else {
                                assert(between(predecessor, id, _successor));
                            }
                            assert(false);
                        }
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
}

impl<'a> SnapshotRouter<'a> {
    pub(crate) closed spec fn valid(&self) -> bool {
        self.driver.model().is_ideal() && valid_tables(self.driver.model(), self.tables@)
    }

    pub(crate) closed spec fn driver(&self) -> &'a Driver {
        self.driver
    }

    /// Uses cached fingers at each hop and the immediate successor when needed.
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
            },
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
        let hosts = positions.iter().enumerate().map(|(i, &member)| {
            let successors = [1, 2, 3].map(|step| positions[(i + step) % positions.len()]);
            let predecessor = positions[(i + positions.len() - 1) % positions.len()];
            (member.value, HostState::new(member, successors, predecessor))
        }).collect();
        let driver = Driver::new(hosts);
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
        let successor_result = driver.route(start, key, None).map(|(owner, hops)| (owner.value, hops));
        let finger_result = router.route(start, key).map(|(owner, hops)| (owner.value, hops));
        assert_eq!(successor_result, Some((95, 111)));
        assert_eq!(finger_result, Some((95, 6)));
        assert_eq!(router.lookup(start, key).map(|owner| owner.value), Some(95));

        let adjacent = positions[1];
        assert_eq!(
            router.route(start, adjacent).map(|(owner, hops)| (owner.value, hops)),
            Some((adjacent.value, 1)),
        );
        assert_eq!(
            router.route(start, start).map(|(owner, hops)| (owner.value, hops)),
            Some((start.value, 0)),
        );
    }
}
