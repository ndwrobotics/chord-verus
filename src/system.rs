use crate::hosts::*;
use vstd::prelude::*;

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

    spec fn init(self) -> bool {
        self.host_states.len() == R + 1 // TODO validate host states and check that all hosts are principals
        && self.network.is_empty()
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
