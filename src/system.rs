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
mod proofs;

verus! {


ghost struct SpecState {
    host_states: Map<HostID, HostState>,
    network: Set<Packet>
}

impl SpecState {

    spec fn is_member(self, id: HostID) -> bool {
        self.host_states.contains_key(id) && self.host_states.index(id).is_live()
    }

    spec fn is_best_succ(self, host: HostID, i: int) -> bool {
        let succs: Seq<HostID> = self.host_states.index(host).successors();
        0 <= i < succs.len() && self.is_member(succs[i]) && forall |j: nat| {0 <= j < i ==> !self.is_member(succs[j as int])}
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

    spec fn next(self, prev: SpecState) -> bool {
        // Register a host that is absent from the pre-state.
        (exists |id: HostID| {
            !prev.host_states.contains_key(id) && self.host_states.contains_key(id) && {
                let new_host = self.host_states.index(id);
                new_host.id() == id
                    && new_host.init()
                    && self.host_states == prev.host_states.insert(id, new_host)
                    && self.network == prev.network
            }
        })
        // Apply the transition to the host stored under the same ID in both maps.
        || (exists |id: HostID, received_packet: Option<Packet>, sent_packet: Option<Packet>| {
            prev.host_states.contains_key(id) && self.host_states.contains_key(id) && {
                let new_host = self.host_states.index(id);
                new_host.id() == id
                    && #[trigger] self.host_states.index(id).step(
                        &prev.host_states.index(id), prev.host_states, received_packet, sent_packet,
                    )
                    && self.host_states == prev.host_states.insert(id, new_host)
                    // A failure must preserve live successors for survivors and the principal threshold.
                    && ((prev.is_member(id) && !self.is_member(id))
                        ==> (self.one_live_successor() && self.sufficient_principals()))
                    // Add sent packets to the network and receive only packets already present.
                    && self.network == match sent_packet {
                        Some(packet) => prev.network.insert(packet),
                        None => prev.network,
                    }
                    && match received_packet {
                        Some(packet) => prev.network.contains(packet),
                        None => true,
                    }
            }
        })
        // Stutter (no state change)
        || self == prev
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
