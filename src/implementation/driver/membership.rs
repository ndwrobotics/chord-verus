//! Membership changes and the runtime check for a safe failure.

use super::{Driver, HostState, SystemAction};
use crate::{hosts::R, ring::{between_exec, HostID}};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{model_hosts_insert, HostAction, SpecState};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

proof fn model_key_count(keys: Set<u64>)
    ensures keys.map_by(|value: u64| HostID { value }, |id: HostID| id.value).len() == keys.len(),
    decreases keys.len(),
{
    broadcast use vstd::set::group_set_lemmas;
    broadcast use Set::lemma_map_by_contains;
    let fwd = |value: u64| HostID { value };
    let rev = |id: HostID| id.value;
    if keys.len() == 0 {
        keys.lemma_len0_is_empty();
        assert(keys.map_by(fwd, rev) =~= Set::empty());
    } else {
        let key = keys.choose();
        let rest = keys.remove(key);
        model_key_count(rest);
        assert(keys.map_by(fwd, rev) =~= rest.map_by(fwd, rev).insert(fwd(key)));
        assert(!rest.map_by(fwd, rev).contains(fwd(key)));
    }
}

impl Driver {
    pub(in crate::implementation) closed spec fn registered_count(&self) -> nat {
        self.hosts@.len()
    }

    pub(in crate::implementation) proof fn registered_count_matches_model(&self)
        ensures self.registered_count() == self.model().host_states.dom().len(),
    {
        model_key_count(self.hosts@.dom());
    }

    pub(in crate::implementation) fn registered_keys(&self) -> (keys: Vec<u64>)
        ensures keys@.no_duplicates(), keys@.len() == self.registered_count(),
            forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) == keys@.contains(id.value),
    {
        let mut keys = Vec::new();
        let iter = self.hosts.keys();
        let ghost all = iter.remaining().unref();
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert forall |i: int, j: int| 0 <= i < j < all.len()
                implies #[trigger] all[i] != #[trigger] all[j] by {
                assert(iter.remaining()[i] != iter.remaining()[j]);
            };
        }
        assert(all.no_duplicates());
        for key in scan: iter
            invariant keys@ == all.take(scan.index()),
                scan.seq().unref() == all,
                all.no_duplicates(),
        {
            proof {
                broadcast use vstd::seq::group_seq_axioms;
                assert(*key == all[scan.index()]);
                assert(all.take(scan.index() + 1) =~= keys@.push(*key));
            }
            keys.push(*key);
        }
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            broadcast use Set::lemma_map_by_contains;
            assert(keys@ =~= all);
            keys@.to_set_ensures();
        }
        keys
    }

    fn is_principal_after_failure(&self, keys: &Vec<u64>, removed: HostID, candidate: HostID) -> (ok: bool)
        requires forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) == keys@.contains(id.value),
        ensures ok ==> self.model().is_principal_excluding(candidate, removed),
    {
        if candidate.value == removed.value || !super::is_live_host(&self.hosts, candidate) {
            return false;
        }
        let mut index = 0;
        while index < keys.len()
            invariant
                index <= keys@.len(),
                candidate != removed, self.model().is_member(candidate),
                forall |i: int| 0 <= i < index ==> #[trigger]
                    self.model().list_does_not_skip(HostID { value: keys@[i] }, candidate, removed),
            decreases keys@.len() - index,
        {
            let key = keys[index];
            let id = HostID::new(key);
            if id.value != key {
                return false;
            }
            if id.value != removed.value {
                if let Some(host) = self.host(id) {
                    if host.is_live
                        && (between_exec(id, candidate, host.successors[0])
                            || between_exec(host.successors[0], candidate, host.successors[1])
                            || between_exec(host.successors[1], candidate, host.successors[2]))
                    {
                        return false;
                    }
                }
            }
            assert(self.model().list_does_not_skip(id, candidate, removed)) by {
                broadcast use vstd::seq::group_seq_axioms;
            };
            index += 1;
        }
        assert forall |id: HostID| self.model().is_member(id) && id != removed
            implies #[trigger] self.model().list_does_not_skip(id, candidate, removed) by {
            assert(keys@.contains(id.value));
        };
        true
    }

    fn has_surviving_successor(&self, id: HostID, removed: HostID) -> (ok: bool)
        ensures ok ==> self.model().has_live_successor_excluding(id, removed),
    {
        if id.value == removed.value {
            return true;
        }
        let host = match self.host(id) {
            Some(host) if host.is_live => host,
            _ => return true,
        };
        let mut index = 0;
        while index < R
            invariant index <= R,
                host.model() == self.model().host_states.index(id),
            decreases R - index,
        {
            let successor = host.successors[index];
            if successor.value != removed.value && super::is_live_host(&self.hosts, successor) {
                proof {
                    broadcast use vstd::seq::group_seq_axioms;
                    assert(host.model().successors().contains(successor));
                    assert(self.model().is_member(successor));
                }
                return true;
            }
            index += 1;
        }
        false
    }

    fn failure_allowed(&self, removed: HostID) -> (ok: bool)
        ensures ok ==> self.model().failure_guard(removed),
    {
        let keys = self.registered_keys();
        let mut index = 0;
        let mut principal_count = 0;
        let ghost mut principals = Set::<HostID>::empty();
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            broadcast use vstd::set::group_set_lemmas;
        }
        while index < keys.len()
            invariant
                index <= keys@.len(), principal_count <= R + 1,
                keys@.no_duplicates(),
                forall |id: HostID| #[trigger] self.model().host_states.contains_key(id) == keys@.contains(id.value),
                principals.len() == principal_count,
                forall |id: HostID| #[trigger] principals.contains(id)
                    ==> self.model().is_principal_excluding(id, removed)
                        && keys@.take(index as int).contains(id.value),
                forall |i: int| 0 <= i < index ==> #[trigger]
                    self.model().has_live_successor_excluding(HostID { value: keys@[i] }, removed),
            decreases keys@.len() - index,
        {
            let key = keys[index];
            let id = HostID::new(key);
            if id.value != key {
                return false;
            }
            if !self.has_surviving_successor(id, removed) {
                return false;
            }
            let ghost before = principals;
            if principal_count < R + 1 && self.is_principal_after_failure(&keys, removed, id) {
                proof {
                    broadcast use vstd::seq::group_seq_axioms;
                    broadcast use vstd::set::group_set_lemmas;
                    if keys@.take(index as int).contains(id.value) {
                        let earlier = keys@.take(index as int).lemma_contains_to_index(id.value);
                        assert(keys@[earlier] == keys@[index as int]);
                    }
                    assert(!principals.contains(id));
                    principals = principals.insert(id);
                }
                principal_count += 1;
            }
            assert forall |p: HostID| #[trigger] principals.contains(p)
                implies self.model().is_principal_excluding(p, removed)
                    && keys@.take(index as int + 1).contains(p.value) by {
                let prefix = keys@.take(index as int);
                assert(keys@.take(index as int + 1) =~= prefix.push(id.value));
                if before.contains(p) {
                    assert(prefix.contains(p.value));
                } else {
                    assert(p == id);
                    assert(keys@.take(index as int + 1)[index as int] == p.value);
                    assert(keys@.take(index as int + 1).contains(p.value));
                    assert(self.model().is_principal_excluding(id, removed));
                }
            };
            index += 1;
        }
        proof {
            assert forall |id: HostID| self.model().is_member(id) && id != removed
                implies #[trigger] self.model().has_live_successor_excluding(id, removed) by {
                assert(keys@.contains(id.value));
            };
        }
        principal_count == R + 1
    }

    pub(crate) fn register(&mut self, id: HostID) -> (applied: bool)
        requires old(self).valid_provenance(),
        ensures final(self).records_membership_change(old(self), SystemAction::Register { id }, applied),
    {
        if self.hosts.contains_key(&id.value) {
            return false;
        }
        let next = HostState::inactive(id);
        let ghost label = SystemAction::Register { id };
        proof {
            broadcast use Set::lemma_map_by_contains;
            self.model().label_registration(id, next.model());
        }
        self.apply_membership_change(id, next, Ghost(label));
        true
    }

    pub(crate) fn join(&mut self, id: HostID, contact: HostID) -> (applied: bool)
        requires old(self).valid_provenance(),
        ensures final(self).records_membership_change(old(self), SystemAction::Host {
            id, action: HostAction::Join { contact }, sent: None, received_from: None,
        }, applied),
    {
        let host = match self.host(id) {
            Some(host) if host.id.value == id.value => host,
            _ => return false,
        };
        let next = match host.join(&self.hosts, contact) {
            Some(next) => next,
            None => return false,
        };
        let ghost label = SystemAction::Host {
            id, action: HostAction::Join { contact }, sent: None, received_from: None,
        };
        proof {
            self.model().label_membership_update(id, next.model(), label);
        }
        self.apply_membership_change(id, next, Ghost(label));
        true
    }

    pub(crate) fn fail(&mut self, id: HostID) -> (applied: bool)
        requires old(self).valid_provenance(),
        ensures final(self).records_membership_change(old(self), SystemAction::Host {
            id, action: HostAction::Fail, sent: None, received_from: None,
        }, applied),
    {
        let host = match self.host(id) {
            Some(host) if host.id.value == id.value && host.is_live => host,
            _ => return false,
        };
        let next = match host.fail(&self.hosts) {
            Some(next) => next,
            None => return false,
        };
        if !self.failure_allowed(id) {
            return false;
        }
        let ghost label = SystemAction::Host {
            id, action: HostAction::Fail, sent: None, received_from: None,
        };
        proof {
            self.model().label_membership_update(id, next.model(), label);
        }
        self.apply_membership_change(id, next, Ghost(label));
        true
    }

    pub(crate) open spec fn records_membership_change(&self, before: &Self, label: SystemAction, applied: bool) -> bool {
        self.valid_provenance() && self.sent_packets() == before.sent_packets()
            && self.send_origins() == before.send_origins()
            && if applied {
                &&& self.execution().states == before.execution().states.push(self.model())
                &&& (before.execution().states.last() == before.model()
                    && before.execution().states.len() == before.actions().len() + 1
                    ==> self.extends_execution(before))
                &&&
                self.actions() == before.actions().push(label)
                    && self.model().next_with_action(before.model(), label)
                    && label.has_valid_origin(before.actions().len(), |edge: nat| before.actions()[edge as int])
                    && (!(label matches SystemAction::Host { action: HostAction::Join { .. }, .. })
                        ==> self.model().next_non_join_with_current_replies(before.model()))
            } else {
                self.model() == before.model() && self.execution() == before.execution()
            }
    }

    fn apply_membership_change(&mut self, id: HostID, next: HostState, Ghost(label): Ghost<SystemAction>)
        requires
            old(self).valid_provenance(), label.sent_packet().is_none(),
            label.has_valid_origin(old(self).actions().len(), |edge: nat| old(self).actions()[edge as int]),
            ({
                let before = old(self).model();
                let after = SpecState::from_parts(before.host_states.insert(id, next.model()), before.network);
                after.next_with_action(before, label)
                    && (!(label matches SystemAction::Host { action: HostAction::Join { .. }, .. })
                        ==> after.next_non_join_with_current_replies(before))
            }),
        ensures final(self).records_membership_change(old(self), label, true),
    {
        let ghost trace = self.execution();
        proof { model_hosts_insert(self.hosts@, id, next); }
        self.hosts.insert(id.value, next);
        self.actions = Ghost(trace.actions.push(label));
        self.states = Ghost(trace.states.push(self.model()));
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            if trace.states.last() == old(self).model() && trace.is_valid() {
                let extended = trace.append_transition(self.model(), label);
                assert(extended == self.execution());
            }
            assert(self.execution().states.take(trace.states.len() as int) =~= trace.states);
            assert(self.actions().take(trace.actions.len() as int) =~= trace.actions);
        }
    }
}

}
