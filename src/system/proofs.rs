use super::{SpecState, SystemAction};
use crate::{
    hosts::{HostAction, HostState, Packet, R},
    ring::{between, HostID},
};
use vstd::prelude::*;

verus! {

proof fn bootstrap_initializes_request_state(state: SpecState, id: HostID)
    requires
        state.init(),
        state.host_states.contains_key(id),
    ensures
        state.host_states.index(id).has_initial_request_state(),
{
}

impl SpecState {
    /// Four live nodes with clockwise successor lists form a valid bootstrap ring.
    #[verifier::rlimit(30)]
    pub(crate) proof fn init_four_node_ring(self, a: HostID, b: HostID, c: HostID, d: HostID)
        requires
            a.value < b.value < c.value < d.value,
            self.host_states.dom() == set![a, b, c, d],
            self.network.is_empty(),
            forall |id: HostID| #[trigger] self.host_states.contains_key(id) ==> {
                let host = self.host_states.index(id);
                host.id() == id && host.is_live()
                    && host.has_initial_request_state() && host.has_valid_positions()
            },
            self.host_states.index(a).successors() == seq![b, c, d],
            self.host_states.index(b).successors() == seq![c, d, a],
            self.host_states.index(c).successors() == seq![d, a, b],
            self.host_states.index(d).successors() == seq![a, b, c],
        ensures self.init(),
    {
        broadcast use vstd::map::group_map_lemmas;
        broadcast use vstd::seq::group_seq_axioms;
        broadcast use vstd::set::group_set_lemmas;

        assert forall |member: HostID| #[trigger] self.is_member(member) implies
            self.has_live_successor(member) by {
            let successors = self.host_states.index(member).successors();
            assert(member == a || member == b || member == c || member == d);
            assert(successors[0] == a || successors[0] == b || successors[0] == c
                || successors[0] == d);
            assert(self.host_states.dom().contains(successors[0]));
            assert(self.host_states.contains_key(successors[0]));
            assert(self.is_member(successors[0]));
            assert(successors.contains(successors[0]));
        };
        assert forall |candidate: HostID| #[trigger] self.host_states.contains_key(candidate) implies
            self.is_principal(candidate) by {
            assert(self.is_member(candidate));
            assert forall |member: HostID| #[trigger] self.is_member(member) implies ({
                let list = self.extended_successor_list(member);
                forall |i: int| 0 <= i && i + 1 < list.len() ==>
                    !#[trigger] between(list[i], candidate, list[i + 1])
            }) by {
                let list = self.extended_successor_list(member);
                assert forall |i: int| 0 <= i && i + 1 < list.len() implies
                    !#[trigger] between(list[i], candidate, list[i + 1]) by {
                    let start = list[i];
                    let end = list[i + 1];
                    assert((start == a && end == b) || (start == b && end == c)
                        || (start == c && end == d) || (start == d && end == a));
                };
            };
        };
        assert(self.principals() =~= self.host_states.dom());
        assert(self.host_states.len() == 4);
        assert(self.invariant());
        assert(self.init());
    }

    pub(crate) open spec fn has_live_successor_excluding(self, member: HostID, removed: HostID) -> bool {
        let successors = self.host_states.index(member).successors();
        member != removed && self.is_member(member) ==>
            exists |s: HostID| #[trigger] successors.contains(s) && s != removed && self.is_member(s)
    }

    pub(crate) open spec fn list_does_not_skip(self, member: HostID, candidate: HostID, removed: HostID) -> bool {
        let list = seq![member] + self.host_states.index(member).successors();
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

    /// The executable guard's survivor predicates describe the baseline post-state invariant.
    proof fn failure_guard_matches_invariant(self, after: Self, id: HostID, next: HostState)
        requires
            after.host_states == self.host_states.insert(id, next),
            !next.is_live(),
        ensures after.invariant() == self.failure_guard(id),
    {
        broadcast use vstd::map::group_map_lemmas;
        broadcast use vstd::set::lemma_set_filter;

        assert forall |member: HostID| #[trigger] after.is_member(member)
            == (member != id && self.is_member(member)) by {};
        assert forall |member: HostID| #[trigger] self.has_live_successor_excluding(member, id)
            == (after.is_member(member) ==> after.has_live_successor(member)) by {
            if after.is_member(member) {
                let successors = self.host_states.index(member).successors();
                assert(after.host_states.index(member).successors() == successors);
                if self.has_live_successor_excluding(member, id) {
                    let live = choose |s: HostID| #[trigger] successors.contains(s)
                        && s != id && self.is_member(s);
                    assert(after.is_member(live));
                }
                if after.has_live_successor(member) {
                    let live = choose |s: HostID| #[trigger] successors.contains(s) && after.is_member(s);
                    assert(live != id && self.is_member(live));
                }
            }
        };

        let principals = after.principals();
        assert forall |p: HostID| #[trigger] principals.contains(p)
            == self.is_principal_excluding(p, id) by {
            if self.is_principal_excluding(p, id) {
                assert(after.is_member(p));
                assert forall |member: HostID| #[trigger] after.is_member(member) implies ({
                    let list = after.extended_successor_list(member);
                    forall |i: int| 0 <= i && i + 1 < list.len() ==> !#[trigger] between(list[i], p, list[i + 1])
                }) by {
                    assert(member != id && self.is_member(member));
                    assert(self.list_does_not_skip(member, p, id));
                    assert(after.extended_successor_list(member) == self.extended_successor_list(member));
                };
            }
            if after.is_principal(p) {
                assert(p != id && self.is_member(p));
                assert forall |member: HostID| #[trigger] self.list_does_not_skip(member, p, id) by {
                    if member != id && self.is_member(member) {
                        assert(after.is_member(member));
                        let list = after.extended_successor_list(member);
                        assert(list == self.extended_successor_list(member));
                        assert(forall |i: int| 0 <= i && i + 1 < list.len()
                            ==> !#[trigger] between(list[i], p, list[i + 1]));
                    }
                };
            }
            assert(principals.contains(p) == after.is_principal(p));
        };

        if after.invariant() {
            assert(forall |member: HostID| #[trigger] self.has_live_successor_excluding(member, id));
            assert(exists |w: Set<HostID>| w.len() >= R + 1
                && (forall |p: HostID| #[trigger] w.contains(p) ==> self.is_principal_excluding(p, id)));
        }
        if self.failure_guard(id) {
            let witnesses = choose |w: Set<HostID>| w.len() >= R + 1
                && (forall |p: HostID| #[trigger] w.contains(p) ==> self.is_principal_excluding(p, id));
            assert(witnesses.subset_of(principals));
            vstd::set_lib::lemma_len_subset(witnesses, principals);
            assert forall |member: HostID| #[trigger] after.is_member(member)
                implies after.has_live_successor(member) by {
                assert(self.has_live_successor_excluding(member, id));
            };
        }
    }

    pub(crate) proof fn label_stutter(self)
        ensures self.next_with_action(self, SystemAction::Stutter), self.next(self),
    {
        assert(self.next_with_action(self, SystemAction::Stutter));
    }

    pub(crate) proof fn label_registration(self, id: HostID, next: HostState)
        requires !self.host_states.contains_key(id), next.id() == id, next.init(),
        ensures ({
            let after = Self::from_parts(self.host_states.insert(id, next), self.network);
            after.next_with_action(self, SystemAction::Register { id }) && after.next(self)
        }),
    {
        let after = Self::from_parts(self.host_states.insert(id, next), self.network);
        assert(after.next_with_action(self, SystemAction::Register { id }));
    }

    /// Lift a host action using the baseline delivery and removal guards.
    pub(crate) proof fn label_host_step(
        self, id: HostID, next: HostState, action: HostAction,
        sent: Option<Packet>, received_from: Option<nat>,
    )
        requires
            self.host_states.contains_key(id),
            next.id() == id,
            next.step_with_action(&self.host_states.index(id), self.host_states, action, sent),
            self.is_member(id) && !next.is_live() ==> self.failure_guard(id),
            match action.received_packet() {
                Some(packet) => self.network.contains(packet),
                None => true,
            },
        ensures ({
            let after = Self::from_parts(self.host_states.insert(id, next), match sent {
                Some(packet) => self.network.insert(packet),
                None => self.network,
            });
            let label = SystemAction::Host { id, action, sent, received_from };
            after.next_with_action(self, label) && after.next(self)
        }),
    {
        let after = Self::from_parts(self.host_states.insert(id, next), match sent {
            Some(packet) => self.network.insert(packet),
            None => self.network,
        });
        if self.is_member(id) && !next.is_live() {
            self.failure_guard_matches_invariant(after, id, next);
        }
        assert(after.next_with_action(self, SystemAction::Host {
            id, action, sent, received_from,
        }));
    }

    pub(super) proof fn packet_discard_stutters(
        self, prev: Self, id: HostID, action: HostAction, sent: Option<Packet>,
    )
        requires self.updates_host(prev, id, action, sent), action.is_discard(),
        ensures self == prev,
    {
        broadcast use vstd::map::group_map_lemmas;

        self.host_states.index(id).action_projects_to_step(
            &prev.host_states.index(id), prev.host_states, action, sent,
        );
        assert(self.host_states =~= prev.host_states);
    }
}

proof fn changed_existing_host_takes_step(prev: SpecState, next: SpecState, id: HostID)
    requires
        next.next(prev),
        prev.host_states.contains_key(id),
        next.host_states.get(id) != prev.host_states.get(id),
    ensures
        next.host_states.contains_key(id),
        exists |received: Option<Packet>, sent: Option<Packet>|
            next.host_states.index(id).step(
                &prev.host_states.index(id), prev.host_states, received, sent,
            ),
{
    broadcast use vstd::map::group_map_lemmas;

    let label = choose |label: SystemAction| #[trigger] next.next_with_action(prev, label);
    match label {
        SystemAction::Stutter => {},
        SystemAction::Register { id: registered } => {
            assert(registered != id);
        },
        SystemAction::Host { id: stepped, action, sent, .. } => {
            assert(stepped == id);
            if action.is_discard() {
                next.packet_discard_stutters(prev, id, action, sent);
            } else {
                next.host_states.index(id).action_projects_to_step(
                    &prev.host_states.index(id), prev.host_states, action, sent,
                );
            }
        },
    }
}

}
