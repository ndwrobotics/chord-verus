//! Evidence recorded at the executable node's host transitions.

use super::BOOTSTRAP_NODES;
use crate::{
    hosts::HostAction,
    implementation::{HostState, Packet},
    ring::HostID,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::host_steps::{bootstrap_host, records_host_step};

verus! {

/// A logical send is identified by the sender and its local host event index.
pub(crate) ghost struct SendOccurrence {
    pub host: u64,
    pub event: nat,
}

pub(crate) ghost struct HostObservation {
    pub action: Option<HostAction>,
    pub sent: Option<Packet>,
    pub received_from: Option<SendOccurrence>,
}

pub(crate) ghost struct NodeTrace {
    pub members: [HostID; BOOTSTRAP_NODES],
    pub index: nat,
    pub states: Seq<HostState>,
    pub events: Seq<HostObservation>,
}

impl NodeTrace {
    pub(crate) open spec fn id(self) -> HostID {
        self.members@[self.index as int]
    }

    pub(crate) open spec fn last(self) -> HostState {
        self.states[self.events.len() as int]
    }

    pub(crate) open spec fn records_send(self, packet: Packet, occurrence: SendOccurrence) -> bool {
        occurrence.host == self.id().value
            && occurrence.event < self.events.len()
            && self.events[occurrence.event as int].sent == Some(packet)
    }

    pub(crate) open spec fn valid_event(self, i: int) -> bool {
        let event = self.events[i];
        records_host_step(self.states[i].model(), self.states[i + 1].model(), event.sent, event.action)
            && (match event.action {
                Some(action) => action.received_packet().is_some() == event.received_from.is_some(),
                None => event.received_from.is_none(),
            })
    }

    pub(crate) open spec fn valid(self) -> bool {
        &&& self.index < BOOTSTRAP_NODES
        &&& self.members@[0].value < self.members@[1].value
            < self.members@[2].value < self.members@[3].value
        &&& self.states.len() == self.events.len() + 1
        &&& bootstrap_host(self.states[0].model(), self.members@, self.index)
        &&& (forall |i: int| 0 <= i < self.states.len() ==> (#[trigger] self.states[i]).model().id() == self.id())
        &&& (forall |i: int| 0 <= i < self.events.len() ==> #[trigger] self.valid_event(i))
    }

    pub(crate) open spec fn append(self, event: HostObservation, next: HostState) -> Self {
        Self { states: self.states.push(next), events: self.events.push(event), ..self }
    }

    pub(crate) open spec fn extends(self, previous: Self) -> bool {
        self == previous || (self.members == previous.members && self.index == previous.index
            && previous.events.len() <= self.events.len()
            && previous.states.len() <= self.states.len()
            && self.events.take(previous.events.len() as int) == previous.events
            && self.states.take(previous.states.len() as int) == previous.states)
    }

    pub(crate) proof fn extends_transitive(self, middle: Self, previous: Self)
        requires self.extends(middle), middle.extends(previous),
        ensures self.extends(previous),
    {
        if self != middle && middle != previous {
            assert(self.events.take(previous.events.len() as int) =~= previous.events);
            assert(self.states.take(previous.states.len() as int) =~= previous.states);
        }
    }

    pub(crate) proof fn append_event(self, event: HostObservation, next: HostState)
        requires
            self.valid(),
            self.append(event, next).valid_event(self.events.len() as int),
        ensures self.append(event, next).valid(), self.append(event, next).extends(self),
    {
        let extended = self.append(event, next);
        assert(extended.events.take(self.events.len() as int) =~= self.events);
        assert(extended.states.take(self.states.len() as int) =~= self.states);
        assert forall |i: int| 0 <= i < extended.states.len()
            implies (#[trigger] extended.states[i]).model().id() == extended.id() by {
            if i == self.states.len() {
                assert(self.last().model().id() == self.id());
            }
        };
        assert forall |i: int| 0 <= i < extended.events.len()
            implies #[trigger] extended.valid_event(i) by {
            if i < self.events.len() {
                assert(self.valid_event(i));
            }
        };
    }
}

} // verus!
