//! In-memory dispatcher for maintenance events.

use super::{CounterExhausted, HostState, Packet};
use crate::ring::HostID;
use std::collections::HashMap;
use vstd::prelude::*;

#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use super::{
    proofs::{history_can_deliver, model_history, model_history_push, model_hosts_insert},
    refinement::{model_hosts, model_packet, refines_step},
};
#[cfg(verus_keep_ghost)]
use crate::system::SpecState;

verus! {

pub(crate) enum Event {
    Stabilize,
    Deliver { sent_index: usize },
    Timeout { request_id: u64 },
}

#[derive(Debug)]
pub(crate) enum Outcome {
    Ignored,
    Applied { sent_index: Option<usize> },
}

/// Keeps a sent-packet history. Delivery by index permits delay, duplication, and reordering.
pub(crate) struct Driver {
    hosts: HashMap<u64, HostState>,
    history: Vec<Packet>,
}

impl Driver {
    pub(crate) closed spec fn model(&self) -> SpecState {
        SpecState::from_parts(model_hosts(self.hosts@), model_history(self.history@))
    }

    pub(crate) fn new(hosts: HashMap<u64, HostState>) -> Self {
        Self { hosts, history: Vec::new() }
    }

    pub(crate) fn step(&mut self, id: HostID, event: Event) -> (result: Result<Outcome, CounterExhausted>)
        ensures
            final(self).model().next(old(self).model()),
            !matches!(result, Ok(Outcome::Applied { .. })) ==> final(self).model() == old(self).model(),
    {
        let ghost states = model_hosts(self.hosts@);
        let ghost history = self.history@;
        proof {
            self.model().stutter();
        }
        let host = match self.hosts.get(&id.value) {
            Some(host) if host.id.value == id.value => *host,
            _ => return Ok(Outcome::Ignored),
        };

        let ghost mut received = None::<Packet>;
        let result = match event {
            Event::Stabilize => host.stabilize_from_successor_req(),
            Event::Timeout { request_id } => host.handle_timeout(&self.hosts, request_id),
            Event::Deliver { sent_index } => {
                if sent_index >= self.history.len() {
                    return Ok(Outcome::Ignored);
                }
                proof {
                    history_can_deliver(history, sent_index as int);
                }
                let packet = self.history[sent_index];
                proof {
                    received = Some(packet);
                }
                host.receive(packet)
            },
        };
        proof {
            assert(refines_step(result, host, states, model_packet(received)));
        }
        let (next, sent) = match result {
            Ok(Some(transition)) => transition,
            Ok(None) => return Ok(Outcome::Ignored),
            Err(error) => return Err(error),
        };

        proof {
            SpecState::maintenance_step(
                states, model_history(history), id, next.model(), model_packet(received), model_packet(sent),
            );
            model_hosts_insert(self.hosts@, id, next);
        }
        self.hosts.insert(id.value, next);
        let sent_index = match sent {
            Some(packet) => {
                let index = self.history.len();
                proof {
                    model_history_push(history, packet);
                }
                self.history.push(packet);
                Some(index)
            },
            None => None,
        };
        Ok(Outcome::Applied { sent_index })
    }
}

} // verus!
