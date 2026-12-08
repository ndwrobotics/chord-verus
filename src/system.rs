#[cfg(verus_keep_ghost)]
use crate::{hosts::R, ring::between};
use crate::{
    hosts::{HostAction, HostState, Packet},
    ring::HostID,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(crate) mod convergence;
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
    pub host_states: Map<HostID, HostState>,
    pub network: Set<Packet>
}

pub(crate) ghost enum SystemAction {
    Stutter,
    Register { id: HostID },
    Host {
        id: HostID,
        action: HostAction,
        sent: Option<Packet>,
        /// The earlier send edge for a handled or discarded packet.
        received_from: Option<nat>,
    },
}

impl SystemAction {
    pub(crate) open spec fn sent_packet(self) -> Option<Packet> {
        match self {
            Self::Host { sent, .. } => sent,
            _ => None,
        }
    }

    /// Checks the send edge cited by a driver action that handles or discards a packet.
    pub(crate) open spec fn has_valid_origin(
        self, edge: nat, actions: spec_fn(nat) -> SystemAction,
    ) -> bool {
        match self {
            Self::Host { action, received_from, .. } => {
                match (action.received_packet(), received_from) {
                    (Some(packet), Some(origin)) =>
                        origin < edge && actions(origin).sent_packet() == Some(packet),
                    (None, None) => true,
                    _ => false,
                }
            },
            _ => true,
        }
    }
}

impl SpecState {

    pub(crate) open spec fn from_parts(host_states: Map<HostID, HostState>, network: Set<Packet>) -> Self {
        Self { host_states, network }
    }

    pub(crate) open spec fn is_member(self, id: HostID) -> bool {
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

    pub(crate) closed spec fn init(self) -> bool {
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
        self, prev: Self, id: HostID, action: HostAction, sent: Option<Packet>,
    ) -> bool {
        let new_host = self.host_states.index(id);
        prev.host_states.contains_key(id) && self.host_states.contains_key(id)
            && new_host.id() == id
            && new_host.step_with_action(&prev.host_states.index(id), prev.host_states, action, sent)
            && self.host_states == prev.host_states.insert(id, new_host)
            // A failure must preserve live successors for survivors and the principal threshold.
            && ((prev.is_member(id) && !self.is_member(id)) ==> self.invariant())
            // Add sent packets to the network and receive only packets already present.
            && self.network == match sent {
                Some(packet) => prev.network.insert(packet),
                None => prev.network,
            }
            && match action.received_packet() {
                Some(packet) => prev.network.contains(packet),
                None => true,
            }
    }

    /// The state-only view of the action-labeled transition.
    pub(crate) closed spec fn next(self, prev: SpecState) -> bool {
        exists |label: SystemAction| #[trigger] self.next_with_action(prev, label)
    }

    /// Checks the selected action against the state transition.
    /// The execution checks the receive's send index separately.
    pub(crate) closed spec fn next_with_action(self, prev: Self, action: SystemAction) -> bool {
        match action {
            SystemAction::Stutter => self == prev,
            SystemAction::Register { id } => self.registers_host(prev, id),
            SystemAction::Host { id, action, sent, .. } => self.updates_host(prev, id, action, sent),
        }
    }

}

pub(crate) ghost struct SpecExecution {
    pub trace_states: spec_fn(nat) -> SpecState,
    pub actions: spec_fn(nat) -> SystemAction,
}

impl SpecExecution {
    pub(crate) open spec fn from_parts(
        trace: spec_fn(nat) -> SpecState, actions: spec_fn(nat) -> SystemAction,
    ) -> Self {
        Self { trace_states: trace, actions }
    }

    pub(crate) open spec fn trace(self, t: nat) -> SpecState {
        (self.trace_states)(t)
    }

    /// Raw packet edge from state `t` to state `t + 1`, including send provenance.
    pub(crate) open spec fn valid_step_at(self, t: nat) -> bool {
        let label = (self.actions)(t);
        self.trace(t + 1).next_with_action(self.trace(t), label)
            && label.has_valid_origin(t, self.actions)
    }

    pub(crate) open spec fn valid_packet_prefix(self, end: nat) -> bool {
        self.trace(0).init()
            && forall |t: nat| t < end ==> #[trigger] self.valid_step_at(t)
    }

    pub(crate) open spec fn current_reply_at(self, t: nat) -> bool {
        self.trace(t + 1).list_changing_reply_is_current(self.trace(t), (self.actions)(t))
    }

    pub(crate) open spec fn valid_prefix(self, end: nat) -> bool {
        self.valid_packet_prefix(end)
            && forall |t: nat| t < end ==> #[trigger] self.current_reply_at(t)
    }

    /// The raw packet projection, before checking the maintenance admission rule.
    pub(crate) open spec fn is_packet_trace(self) -> bool {
        self.trace(0).init()
            && forall |t: nat| #[trigger] self.valid_step_at(t)
    }

    /// Only replies that carry a live sender's current list may change a successor list.
    pub(crate) open spec fn is_valid(self) -> bool {
        self.is_packet_trace() && self.list_changing_replies_are_current()
    }
}

}
