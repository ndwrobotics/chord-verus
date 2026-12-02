#[cfg(verus_keep_ghost)]
use crate::{hosts::R, ring::between};
use crate::{
    hosts::{HostState, Packet},
    ring::HostID,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod convergence;
#[cfg(verus_keep_ghost)]
mod invariant;
#[cfg(verus_keep_ghost)]
mod preservation;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
mod topology;

verus! {


pub(crate) ghost struct SpecState {
    host_states: Map<HostID, HostState>,
    network: Set<Packet>
}

impl SpecState {

    pub(crate) closed spec fn from_parts(host_states: Map<HostID, HostState>, network: Set<Packet>) -> Self {
        Self { host_states, network }
    }

    spec fn is_member(self, id: HostID) -> bool {
        self.host_states.contains_key(id) && self.host_states.index(id).is_live()
    }

    spec fn is_best_succ(self, host: HostID, i: int) -> bool {
        let succs: Seq<HostID> = self.host_states.index(host).successors();
        0 <= i < succs.len() && self.is_member(succs[i])
            && forall |j: int| 0 <= j < i ==> !self.is_member(#[trigger] succs[j])
    }

    pub(crate) closed spec fn best_succ(self, host: HostID) -> Option<HostID> {
        let i = choose |i: int| self.is_best_succ(host, i);
        if self.is_best_succ(host, i){
            Some(self.host_states.index(host).successors()[i])
        } else {
            None
        }
    }

    pub(crate) closed spec fn best_descendant(self, host: HostID, k: nat) -> Option<HostID>
    decreases k {
        if k == 0 {
            Some(host)
        } else {
            match self.best_succ(host) {
                Some(succ) => self.best_descendant(succ, (k - 1) as nat),
                None => None,
            }
        }
    }

    pub(crate) closed spec fn is_ring_member(self, host: HostID) -> bool {
        self.is_member(host) && exists |k: nat| k > 0 && self.best_descendant(host, k) == Some(host)
    }

    pub(crate) closed spec fn is_appendage_member(self, host: HostID) -> bool {
        self.is_member(host) && !self.is_ring_member(host)
    }

    /// ConnectedAppendages (Zave, Section VI-C). Every appendage member
    /// reaches a ring member in finitely many best-successor steps.
    pub(crate) closed spec fn connected_appendages(self) -> bool {
        forall |appendage: HostID| #[trigger] self.is_appendage_member(appendage) ==> {
            exists |steps: nat, ring_member: HostID|
                #[trigger] self.best_descendant(appendage, steps) == Some(ring_member)
                    && #[trigger] self.is_ring_member(ring_member)
        }
    }

    pub(crate) closed spec fn at_least_one_ring(self) -> bool {
        exists |h: HostID| self.is_ring_member(h)
    }

    pub(crate) closed spec fn at_most_one_ring(self) -> bool {
        forall |h: HostID, g: HostID| {
            self.is_ring_member(h) && self.is_ring_member(g) ==> exists |k: nat| self.best_descendant(g, k) == Some(h)
        }
    }

    /// OrderedRing (Zave, Section VI-C). A ring edge skips no other ring member.
    pub(crate) closed spec fn ordered_ring(self) -> bool {
        forall |h: HostID| #[trigger] self.is_ring_member(h) ==> {
            match self.best_succ(h) {
                None => false,
                Some(succ) => forall |g: HostID| {
                    self.is_ring_member(g)
                        ==> !(#[trigger] between(h, g, succ))
                }
            }
        }
    }

    spec fn init(self) -> bool {
        self.host_states.len() == R + 1
            && self.network.is_empty()
            && self.invariant()
            && (forall |id: HostID| #[trigger] self.host_states.contains_key(id) ==> {
                let host = self.host_states.index(id);
                host.id() == id
                    && host.successors().len() == R
                    && host.has_valid_positions()
                    && host.has_initial_request_state()
            })
    }

    spec fn registers_host(self, prev: Self, id: HostID) -> bool {
        let new_host = self.host_states.index(id);
        !prev.host_states.contains_key(id) && self.host_states.contains_key(id)
            && new_host.id() == id && new_host.init()
            && self.host_states == prev.host_states.insert(id, new_host)
            && self.network == prev.network
    }

    spec fn updates_host(
        self, prev: Self, id: HostID, received: Option<Packet>, sent: Option<Packet>,
    ) -> bool {
        let new_host = self.host_states.index(id);
        prev.host_states.contains_key(id) && self.host_states.contains_key(id)
            && new_host.id() == id
            && new_host.step(&prev.host_states.index(id), prev.host_states, received, sent)
            && self.host_states == prev.host_states.insert(id, new_host)
            // A failure must preserve live successors for survivors and the principal threshold.
            && ((prev.is_member(id) && !self.is_member(id)) ==> self.invariant())
            // Add sent packets to the network and receive only packets already present.
            && self.network == match sent {
                Some(packet) => prev.network.insert(packet),
                None => prev.network,
            }
            && match received {
                Some(packet) => prev.network.contains(packet),
                None => true,
            }
    }

    pub(crate) closed spec fn next(self, prev: SpecState) -> bool {
        (exists |id: HostID| self.registers_host(prev, id))
        || (exists |id: HostID, received: Option<Packet>, sent: Option<Packet>|
            self.updates_host(prev, id, received, sent))
        || self == prev
    }

    pub(crate) proof fn stutter(self)
        ensures self.next(self),
    {
    }

    /// Lifts a maintenance step and its packet history into the system transition.
    pub(crate) proof fn maintenance_step(
        states: Map<HostID, HostState>, history: Set<Packet>, id: HostID,
        next: HostState, received: Option<Packet>, sent: Option<Packet>,
    )
        requires
            states.contains_key(id),
            next.id() == id,
            next.is_live() == states.index(id).is_live(),
            next.step(&states.index(id), states, received, sent),
            match received {
                Some(packet) => history.contains(packet),
                None => true,
            },
        ensures
            Self::from_parts(states.insert(id, next), match sent {
                Some(packet) => history.insert(packet),
                None => history,
            }).next(Self::from_parts(states, history)),
    {
        let prev = Self::from_parts(states, history);
        let after = Self::from_parts(states.insert(id, next), match sent {
            Some(packet) => history.insert(packet),
            None => history,
        });
        assert(after.updates_host(prev, id, received, sent));
    }

}

struct SpecExecution {
    trace: spec_fn(nat) -> SpecState,
}

impl SpecExecution {
    spec fn is_valid(self) -> bool {
        (self.trace)(0).init()
            && forall |t: nat| #[trigger] (self.trace)(t + 1).next((self.trace)(t))
    }
}

}
