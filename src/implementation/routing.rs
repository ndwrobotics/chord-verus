//! Host transitions for successor lookup.

#[cfg(verus_keep_ghost)]
use super::refinement::{executes, refines_step};
use super::{CounterExhausted, EventResult, HostState, Message, Packet};
#[cfg(verus_keep_ghost)]
use crate::hosts::{self, routing::owner_on_edge, HostAction};
#[cfg(verus_keep_ghost)]
use crate::ring::{clockwise_rank, unskipped_arc_advances};
use crate::{
    ring::{between_exec, HostID},
    system::SpecState,
};
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub(crate) enum LookupStatus {
    Idle,
    Waiting { peer: HostID, key: HostID, request_id: u64, remaining: usize },
    Found(HostID),
    Incomplete,
}

impl LookupStatus {
    pub(crate) open spec fn model(self) -> hosts::LookupStatus {
        match self {
            Self::Idle => hosts::LookupStatus::Idle,
            Self::Waiting { peer, key, request_id, remaining } => hosts::LookupStatus::Waiting {
                peer, key, request_id: request_id as nat, remaining: remaining as nat,
            },
            Self::Found(owner) => hosts::LookupStatus::Found(owner),
            Self::Incomplete => hosts::LookupStatus::Incomplete,
        }
    }
}

fn resolve_edge(member: HostID, key: HostID, successor: HostID) -> (owner: Option<HostID>)
    ensures owner == owner_on_edge(member, key, successor),
{
    if member.value == key.value {
        Some(member)
    } else if key.value == successor.value || between_exec(member, key, successor) {
        Some(successor)
    } else {
        None
    }
}

impl HostState {
    pub(super) fn matches_lookup(&self, peer: HostID, request_id: u64) -> (matches: bool)
        ensures matches == self.refine().matches_lookup(peer, request_id as nat),
    {
        matches!(self.lookup, LookupStatus::Waiting { peer: expected, request_id: id, .. }
            if peer.value == expected.value && request_id == id)
    }

    fn send_lookup(&self, peer: HostID, key: HostID, remaining: usize) -> (result: EventResult)
        ensures executes(result, Some(self.refine().send_lookup(peer, key, remaining as nat))),
    {
        let request_id = self.next_lookup_id;
        let Some(next_lookup_id) = request_id.checked_add(1) else { return Err(CounterExhausted); };
        let next = Self {
            lookup: LookupStatus::Waiting { peer, key, request_id, remaining },
            next_lookup_id,
            ..self.copy_state()
        };
        let packet = Packet { src: self.id, dst: peer, msg: Message::LookupRequest { request_id } };
        Ok(Some((next, Some(packet))))
    }

    /// Begins a protocol lookup and sends the first successor query.
    pub(super) fn begin_lookup(&self, start: HostID, key: HostID, limit: usize) -> (result: EventResult)
        ensures
            executes(result, self.refine().begin_lookup(start, key, limit as nat)),
            forall |states: Map<HostID, hosts::HostState>| refines_step(
                result, *self, states, HostAction::StartLookup { start, key, limit: limit as nat },
            ),
    {
        if !self.is_live || matches!(self.lookup, LookupStatus::Waiting { .. }) || limit == 0 {
            return Ok(None);
        }
        self.send_lookup(start, key, limit)
    }

    pub(super) fn accept_lookup_reply(&self, src: HostID, request_id: u64, successor: HostID)
        -> (result: EventResult)
        requires self.is_live,
        ensures executes(result, self.refine().accept_lookup_reply(src, self.id, request_id as nat, successor)),
    {
        let LookupStatus::Waiting { peer, key, request_id: expected, remaining } = self.lookup else {
            return Ok(None);
        };
        if src.value != peer.value || request_id != expected {
            return Ok(None);
        }
        let lookup = if let Some(owner) = resolve_edge(src, key, successor) {
            LookupStatus::Found(owner)
        } else if remaining > 1 {
            return self.send_lookup(successor, key, remaining - 1);
        } else {
            LookupStatus::Incomplete
        };
        Ok(Some((Self { lookup, ..self.copy_state() }, None)))
    }

    pub(super) fn lookup_timeout(&self, request_id: u64) -> (result: EventResult)
        ensures
            executes(result, self.refine().lookup_timeout(request_id as nat)),
            forall |states: Map<HostID, hosts::HostState>| refines_step(
                result, *self, states, HostAction::LookupTimeout { request_id: request_id as nat },
            ),
    {
        if !self.is_live || !matches!(self.lookup, LookupStatus::Waiting { request_id: id, .. } if id == request_id) {
            return Ok(None);
        }
        Ok(Some((Self { lookup: LookupStatus::Incomplete, ..self.copy_state() }, None)))
    }
}

/// State carried by the read-only snapshot walk.
pub(super) struct Lookup {
    pub(super) key: HostID,
    pub(super) member: HostID,
    pub(super) remaining: usize,
    pub(super) visited: Ghost<Set<u64>>,
}

pub(super) enum LookupStep {
    Found(HostID),
    Continue(Lookup),
    Incomplete,
}

impl Lookup {
    pub(super) open spec fn valid_for(self, state: SpecState, registered: Set<u64>) -> bool {
        &&& state.is_member(self.member)
        &&& self.visited@.subset_of(registered)
        &&& self.visited@.len() + self.remaining == registered.len() + 1
        &&& self.remaining > 0
        &&& forall |value: u64| #[trigger] self.visited@.contains(value) ==>
            clockwise_rank(self.key, HostID { value }) <= clockwise_rank(self.key, self.member)
    }
}

impl HostState {
    /// Starts a lookup at a live position with one hop available per registered position.
    pub(super) fn start_lookup(
        &self, member: HostID, key: HostID, limit: usize,
        Ghost(state): Ghost<SpecState>, Ghost(registered): Ghost<Set<u64>>,
    ) -> (lookup: Option<Lookup>)
        requires
            state.host_states.contains_key(member),
            self.refine() == state.host_states.index(member),
            registered.contains(member.value), limit == registered.len(),
        ensures
            lookup.is_some() == state.is_member(member),
            lookup matches Some(cursor) ==> cursor.valid_for(state, registered)
                && cursor.member == member && cursor.key == key && cursor.remaining == limit,
    {
        if !self.is_live {
            return None;
        }
        proof {
            broadcast use vstd::set::group_set_lemmas;
            assert(0 < limit);
        }
        Some(Lookup {
            key,
            member,
            remaining: limit,
            visited: Ghost(Set::empty().insert(member.value)),
        })
    }

    /// Uses the current host's first successor to finish the lookup or advance one hop.
    pub(super) fn advance_lookup(
        &self, lookup: Lookup, Ghost(state): Ghost<SpecState>, Ghost(registered): Ghost<Set<u64>>,
    ) -> (step: LookupStep)
        requires
            state.is_ideal(),
            forall |id: HostID| #[trigger] state.is_member(id) ==> registered.contains(id.value),
            lookup.valid_for(state, registered),
            self.refine() == state.host_states.index(lookup.member),
        ensures
            match step {
                LookupStep::Found(owner) => state.is_key_owner(lookup.key, owner),
                LookupStep::Continue(next) => next.valid_for(state, registered)
                    && next.key == lookup.key
                    && next.member == state.first_successor(lookup.member)
                    && next.remaining + 1 == lookup.remaining,
                LookupStep::Incomplete => false,
            },
    {
        if !self.is_live {
            return LookupStep::Incomplete;
        }
        let member = lookup.member;
        let key = lookup.key;
        let successor = self.successors[0];
        proof { state.ideal_first_successor(member); }
        if let Some(owner) = resolve_edge(member, key, successor) {
            proof {
                if member == key {
                    state.exact_member_owns_key(key);
                } else {
                    state.successor_owns_keys_on_edge(member, successor, key);
                }
            }
            return LookupStep::Found(owner);
        }

        // The rank increases on every hop, so the next member uses a fresh slot in the bound.
        let ghost visited = lookup.visited@.insert(successor.value);
        proof {
            broadcast use vstd::set::group_set_lemmas;
            unskipped_arc_advances(key, member, successor);
            assert(!lookup.visited@.contains(successor.value));
            assert(registered.contains(successor.value));
            assert(visited.subset_of(registered));
            vstd::set_lib::lemma_len_subset(visited, registered);
            assert(lookup.remaining > 1);
        }
        if lookup.remaining <= 1 {
            return LookupStep::Incomplete;
        }
        LookupStep::Continue(Lookup {
            key,
            member: successor,
            remaining: lookup.remaining - 1,
            visited: Ghost(visited),
        })
    }
}

} // verus!
