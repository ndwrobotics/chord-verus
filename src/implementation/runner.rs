//! Deterministic maintenance for a fixed bootstrap ring.

use super::{
    driver::{Driver, Event, Outcome, RequestTimer, TimerStatus},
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

#[derive(Clone, Copy)]
enum Work {
    Deliver { sent_index: usize },
    Timeout(RequestTimer),
}

impl Work {
    spec fn has_valid_origin(self, send_count: nat) -> bool {
        match self {
            Self::Deliver { sent_index } => sent_index < send_count,
            Self::Timeout(_) => true,
        }
    }
}

pub(crate) struct Runner {
    driver: Driver,
    next_host: usize,
    queue: Vec<Work>,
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
            && forall |i: int| 0 <= i < self.queue@.len() ==>
                #[trigger] self.queue@[i].has_valid_origin(self.driver.send_origins().len())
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
        Self { driver, next_host: 0, queue: Vec::new() }
    }

    fn remove_work(&mut self, position: usize)
        requires old(self).valid(), position < old(self).queue@.len(),
        ensures
            final(self).valid(),
            final(self).driver == old(self).driver,
            final(self).next_host == old(self).next_host,
            final(self).queue@.len() + 1 == old(self).queue@.len(),
    {
        let ghost queue = self.queue@;
        self.queue.remove(position);
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert forall |i: int| 0 <= i < self.queue@.len() implies
                #[trigger] self.queue@[i].has_valid_origin(self.driver.send_origins().len()) by {
                let prior = if i < position { i } else { i + 1 };
                assert(self.queue@[i] == queue[prior]);
            };
        }
    }

    fn enqueue_send(&mut self, sent_index: usize)
        requires old(self).valid(), sent_index < old(self).driver.send_origins().len(),
        ensures
            final(self).valid(),
            final(self).driver == old(self).driver,
            final(self).next_host == old(self).next_host,
    {
        let packet = self.driver.sent_packet(sent_index);
        self.queue.push(Work::Deliver { sent_index });
        if let Some(timer) = RequestTimer::for_packet(packet) {
            self.queue.push(Work::Timeout(timer));
        }
    }

    /// Selects the oldest eligible work. Retired timers can be removed
    /// without a protocol step because their request is no longer outstanding.
    fn next_work(&mut self) -> (selection: Option<(usize, HostID, Event)>)
        requires old(self).valid(),
        ensures
            final(self).valid(),
            final(self).driver == old(self).driver,
            final(self).next_host == old(self).next_host,
            match selection {
                Some((position, _, _)) => position < final(self).queue@.len(),
                None => true,
            },
    {
        let mut position = 0;
        while position < self.queue.len()
            invariant
                self.valid(),
                self.driver == old(self).driver,
                self.next_host == old(self).next_host,
                position <= self.queue@.len(),
            decreases self.queue@.len() - position,
        {
            assert(self.queue@[position as int].has_valid_origin(self.driver.send_origins().len()));
            match self.queue[position] {
                Work::Deliver { sent_index } => {
                    let packet = self.driver.sent_packet(sent_index);
                    if !self.driver.delivery_deferred(packet) {
                        return Some((position, packet.dst, Event::Deliver { sent_index }));
                    }
                },
                Work::Timeout(timer) => match self.driver.timer_status(timer) {
                    TimerStatus::Ready => {
                        return Some((position, timer.host, Event::Timeout { request_id: timer.request_id }));
                    },
                    TimerStatus::Retired => {
                        self.remove_work(position);
                        continue;
                    },
                    TimerStatus::Waiting => {},
                },
            }
            position += 1;
        }
        None
    }

    /// Runs one eligible queued event, or gives the next host a stabilization
    /// turn when nothing in the queue can run.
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
        let (position, id, event) = match self.next_work() {
            Some((position, id, event)) => (Some(position), id, event),
            None => (None, HostID::new(self.next_host as u64), Event::Stabilize),
        };
        let ghost send_count = self.driver.send_origins().len();
        let ghost queue = self.queue@;
        let result = self.driver.step(id, event);
        assert(send_count <= self.driver.send_origins().len());
        assert forall |i: int| 0 <= i < self.queue@.len() implies
            #[trigger] self.queue@[i].has_valid_origin(self.driver.send_origins().len()) by {
            assert(queue[i].has_valid_origin(send_count));
        };
        assert(self.valid());
        if result.is_ok() {
            if let Some(position) = position {
                self.remove_work(position);
            } else {
                self.next_host = (self.next_host + 1) % BOOTSTRAP_SIZE;
            }
            if let Ok(Outcome::Applied { sent_index: Some(index) }) = result {
                self.enqueue_send(index);
            }
        }
        result
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Driver, Event, HostState, Outcome, RequestTimer, Runner, Work, BOOTSTRAP_SIZE};
    use crate::{implementation::Message, ring::HostID};
    use std::collections::HashMap;

    #[test]
    fn runner_defers_a_busy_trigger_until_the_recipient_finishes_its_query() {
        let mut runner = Runner::new();
        let [owner, notifying_host] = [0, 3].map(HostID::new);

        // Produce a notification for host 0 but delay it until host 0 has
        // started its own stabilization query.
        for (host, event) in [
            (notifying_host, Event::Stabilize),
            (owner, Event::Deliver { sent_index: 0 }),
            (notifying_host, Event::Deliver { sent_index: 1 }),
            (owner, Event::Stabilize),
        ] {
            assert!(matches!(
                runner.driver.step(host, event).unwrap(),
                Outcome::Applied { sent_index: Some(_) }
            ));
        }
        runner.enqueue_send(2);
        runner.enqueue_send(3);

        // The queued notification waits while the later request and reply run.
        // Once host 0 is idle, the original notification runs before newer work.
        for expected_index in 4..=6 {
            assert!(matches!(
                runner.step().unwrap(),
                Outcome::Applied { sent_index: Some(index) } if index == expected_index
            ));
        }
        assert!(matches!(
            runner.driver.sent_packet(6).msg,
            Message::RectifyRequest { candidate, .. } if candidate.value == notifying_host.value
        ));
        assert_eq!(runner.driver.sent_packet(6).src.value, owner.value);

        // Both rectification exchanges finish, including the deferred one.
        for expected_index in 7..=9 {
            assert!(matches!(
                runner.step().unwrap(),
                Outcome::Applied { sent_index: Some(index) } if index == expected_index
            ));
        }
        for _ in 0..2 {
            assert!(matches!(runner.step().unwrap(), Outcome::Applied { sent_index: None }));
        }
        assert!(runner.next_work().is_none());
    }

    #[test]
    fn runner_times_out_dead_peers_and_ignores_retired_timers() {
        // A fixture with four live members and an absent former member at 1.
        // Both node 0's initial successor and node 2's predecessor refer to 1.
        let host = |id, successors: [u64; 3], predecessor| {
            HostState::new(HostID::new(id), successors.map(HostID::new), HostID::new(predecessor))
        };
        let mut runner = Runner {
            driver: Driver::new(HashMap::from([
                (0, host(0, [1, 2, 3], 4)),
                (2, host(2, [3, 4, 0], 1)),
                (3, host(3, [4, 0, 1], 2)),
                (4, host(4, [0, 1, 2], 3)),
            ])),
            next_host: 0,
            queue: Vec::new(),
        };

        // The first timeout rotates the successors and sends a fresh request.
        assert!(matches!(runner.step().unwrap(), Outcome::Applied { sent_index: Some(0) }));
        assert!(matches!(runner.step().unwrap(), Outcome::Ignored));
        assert!(matches!(runner.step().unwrap(), Outcome::Applied { sent_index: Some(1) }));
        let retry = runner.driver.sent_packet(1);
        assert_eq!(retry.dst.value, 2);
        assert!(matches!(retry.msg, Message::StabilizeFromSuccessorReq { request_id: 1 }));

        // A live peer replies. Its retired timer cannot interfere with the
        // subsequent predecessor query or prevent that query's timeout.
        for expected_index in 2..=3 {
            assert!(matches!(
                runner.step().unwrap(),
                Outcome::Applied { sent_index: Some(index) } if index == expected_index
            ));
        }
        let candidate_query = runner.driver.sent_packet(3);
        assert_eq!(candidate_query.dst.value, 1);
        assert!(matches!(
            candidate_query.msg,
            Message::StabilizeFromPredecessorReq { request_id: 2 }
        ));

        // A delayed timer for request 0 has the same requester and dead peer
        // as request 2. The scheduler must reject it by ID.
        let retired_timer = RequestTimer::for_packet(runner.driver.sent_packet(0)).unwrap();
        runner.queue.insert(0, Work::Timeout(retired_timer));
        assert!(matches!(runner.step().unwrap(), Outcome::Ignored));
        assert!(matches!(runner.step().unwrap(), Outcome::Applied { sent_index: Some(4) }));
        assert!(matches!(runner.driver.sent_packet(4).msg, Message::RectifyTrigger { .. }));

        // Rectification also queries the absent predecessor and finishes on timeout.
        assert!(matches!(runner.step().unwrap(), Outcome::Applied { sent_index: Some(5) }));
        let rectify_query = runner.driver.sent_packet(5);
        assert_eq!(rectify_query.dst.value, 1);
        assert!(matches!(rectify_query.msg, Message::RectifyRequest { request_id: 0, .. }));
        assert!(matches!(runner.step().unwrap(), Outcome::Ignored));
        assert!(matches!(runner.step().unwrap(), Outcome::Applied { sent_index: None }));
        assert!(runner.queue.is_empty());

        // The scheduler goes on to stabilize the next live host.
        assert!(matches!(runner.step().unwrap(), Outcome::Ignored));
        assert!(matches!(runner.step().unwrap(), Outcome::Applied { sent_index: Some(6) }));
        assert_eq!(runner.driver.sent_packet(6).src.value, 2);
    }

    #[test]
    fn runner_completes_exchanges_and_wraps_to_the_first_host() {
        let mut runner = Runner::new();

        // On the initial ring each exchange sends a stabilization query and
        // reply, a rectify trigger, and a rectification query and reply.
        for turn in 0..2 * BOOTSTRAP_SIZE {
            let expected_host = turn % BOOTSTRAP_SIZE;
            assert_eq!(runner.next_host, expected_host);
            for packet in 0..5 {
                let expected_index = turn * 5 + packet;
                assert!(matches!(
                    runner.step().unwrap(),
                    Outcome::Applied { sent_index: Some(index) } if index == expected_index
                ));
                if packet == 0 {
                    assert_eq!(runner.driver.sent_packet(expected_index).src.value, expected_host as u64);
                }
                assert_eq!(runner.next_host, (expected_host + 1) % BOOTSTRAP_SIZE);
            }
            assert!(matches!(
                runner.step().unwrap(),
                Outcome::Applied { sent_index: None }
            ));
        }
        assert_eq!(runner.next_host, 0);
    }
}
