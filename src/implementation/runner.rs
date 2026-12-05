//! Deterministic maintenance for a fixed bootstrap ring.

use super::{
    driver::{Driver, Event, Outcome},
    CounterExhausted, HostState,
};
use crate::{hosts::R, ring::HostID};
use std::collections::HashMap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::proofs::model_hosts_insert;
#[cfg(verus_keep_ghost)]
use crate::{
    ring::M,
    system::{SpecState, SystemAction},
};

verus! {

const BOOTSTRAP_SIZE: usize = R + 1;

pub(crate) struct Runner {
    driver: Driver,
    next_host: usize,
    pending_delivery: Option<usize>,
}

impl Runner {
    pub(crate) closed spec fn model(&self) -> SpecState {
        self.driver.model()
    }

    pub(crate) closed spec fn actions(&self) -> Seq<SystemAction> {
        self.driver.actions()
    }

    pub(crate) closed spec fn valid(&self) -> bool {
        self.driver.valid_provenance()
            && self.next_host < BOOTSTRAP_SIZE
            && match self.pending_delivery {
                Some(index) => index < self.driver.send_origins().len(),
                None => true,
            }
    }

    pub(crate) fn new() -> (runner: Self)
        ensures runner.model().init(), runner.actions().len() == 0, runner.valid(),
    {
        let a = HostID::new(0);
        let b = HostID::new(1);
        let c = HostID::new(2);
        let d = HostID::new(3);
        let first = HostState::new(a, [b, c, d], d);
        let second = HostState::new(b, [c, d, a], a);
        let third = HostState::new(c, [d, a, b], b);
        let fourth = HostState::new(d, [a, b, c], c);

        let mut hosts = HashMap::new();
        proof { model_hosts_insert(hosts@, a, first); }
        hosts.insert(a.value, first);
        proof { model_hosts_insert(hosts@, b, second); }
        hosts.insert(b.value, second);
        proof { model_hosts_insert(hosts@, c, third); }
        hosts.insert(c.value, third);
        proof { model_hosts_insert(hosts@, d, fourth); }
        hosts.insert(d.value, fourth);

        let driver = Driver::new(hosts);
        proof {
            broadcast use vstd::map::group_map_lemmas;
            broadcast use vstd::seq::group_seq_axioms;
            broadcast use Set::lemma_map_by_contains;
            assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
            HostID::from_in_range(0);
            HostID::from_in_range(1);
            HostID::from_in_range(2);
            HostID::from_in_range(3);
            let state = driver.model();
            assert(state.host_states.dom() =~= set![a, b, c, d]);
            assert(state.host_states.index(a).successors() =~= seq![b, c, d]);
            assert(state.host_states.index(b).successors() =~= seq![c, d, a]);
            assert(state.host_states.index(c).successors() =~= seq![d, a, b]);
            assert(state.host_states.index(d).successors() =~= seq![a, b, c]);
            state.init_four_node_ring(a, b, c, d);
        }
        Self { driver, next_host: 0, pending_delivery: None }
    }

    /// Runs one event. A host's maintenance exchange gets the next delivery
    /// slot for each packet it emits. The next host starts when the chain ends.
    pub(crate) fn step(&mut self) -> (result: Result<Outcome, CounterExhausted>)
        requires old(self).valid(),
        ensures
            final(self).valid(),
            ({
                let before = old(self).actions();
                let action = final(self).actions()[before.len() as int];
                final(self).actions() == before.push(action)
                    && final(self).model().next_with_action(old(self).model(), action)
                    && action.has_valid_origin(before.len(), |t: nat| before[t as int])
            }),
    {
        let (id, event) = match self.pending_delivery {
            Some(sent_index) => (
                self.driver.sent_destination(sent_index),
                Event::Deliver { sent_index },
            ),
            None => (HostID::new(self.next_host as u64), Event::Stabilize),
        };
        let result = self.driver.step(id, event);
        match result {
            Ok(Outcome::Applied { sent_index: Some(index) }) => {
                self.pending_delivery = Some(index);
            },
            Ok(_) => {
                self.pending_delivery = None;
                self.next_host = (self.next_host + 1) % BOOTSTRAP_SIZE;
            },
            Err(_) => {},
        }
        result
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Outcome, Runner, BOOTSTRAP_SIZE};

    #[test]
    fn runner_completes_exchanges_and_wraps_to_the_first_host() {
        let mut runner = Runner::new();

        // On the initial ring each exchange sends a stabilization query and
        // reply, a rectify trigger, and a rectification query and reply.
        for turn in 0..2 * BOOTSTRAP_SIZE {
            let expected_host = turn % BOOTSTRAP_SIZE;
            assert_eq!(runner.next_host, expected_host);
            assert!(runner.pending_delivery.is_none());
            for packet in 0..5 {
                let expected_index = turn * 5 + packet;
                assert!(matches!(
                    runner.step().unwrap(),
                    Outcome::Applied { sent_index: Some(index) } if index == expected_index
                ));
                if packet == 0 {
                    assert_eq!(runner.driver.sent_source(expected_index).value, expected_host as u64);
                }
                assert_eq!(runner.pending_delivery, Some(expected_index));
                assert_eq!(runner.next_host, expected_host);
            }
            assert!(matches!(
                runner.step().unwrap(),
                Outcome::Applied { sent_index: None }
            ));
        }
        assert_eq!(runner.next_host, 0);
        assert!(runner.pending_delivery.is_none());
    }
}
