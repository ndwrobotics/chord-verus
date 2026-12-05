//! Deterministic maintenance for a fixed bootstrap ring.

use super::{
    driver::{Driver, Event, Outcome, RequestTimer, TimerStatus},
    CounterExhausted, HostState, Message,
};
use crate::{hosts::R, ring::HostID};
use std::collections::HashMap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{proofs::model_hosts_insert, Packet};
#[cfg(verus_keep_ghost)]
use crate::{
    ring::M,
    system::{SpecState, SystemAction},
};

mod recovery;
mod progress;
pub(super) mod membership;

verus! {

pub(crate) const BOOTSTRAP_SIZE: usize = R + 1;

#[derive(Clone, Copy)]
enum Work {
    Deliver { sent_index: usize },
    Timeout(RequestTimer),
}

impl Work {
    spec fn valid_for(self, sent: Seq<Packet>) -> bool {
        match self {
            Self::Deliver { sent_index } => sent_index < sent.len()
                && sent[sent_index as int].model().stabilization_reply().is_none(),
            Self::Timeout(_) => true,
        }
    }
}

pub(crate) struct Runner {
    driver: Driver,
    next_host: usize,
    queue: Vec<Work>,
    /// The send index of the reply that must run before the ordinary queue.
    immediate_reply: Option<usize>,
}

impl Runner {
    pub(crate) closed spec fn execution(&self) -> crate::system::FiniteExecution {
        self.driver.execution()
    }

    pub(crate) closed spec fn model(&self) -> SpecState {
        self.driver.model()
    }

    pub(crate) closed spec fn actions(&self) -> Seq<SystemAction> {
        self.driver.actions()
    }

    pub(crate) closed spec fn valid(&self) -> bool {
        self.driver.valid_provenance()
            && self.next_host < BOOTSTRAP_SIZE
            && (forall |i: int| 0 <= i < self.queue@.len() ==>
                #[trigger] self.queue@[i].valid_for(self.driver.sent_packets()))
            && match self.immediate_reply {
                Some(index) => index < self.driver.sent_packets().len()
                    && self.driver.sent_packets()[index as int].model().stabilization_reply().is_some()
                    && self.driver.delivery_has_current_reply(Event::Deliver { sent_index: index }),
                None => true,
            }
    }

    pub(crate) fn new() -> (runner: Self)
        ensures runner.model().init(), runner.actions().len() == 0, runner.valid(),
            runner.round_boundary(), runner.round_capacity(1),
            forall |rounds: nat| rounds * progress::MAX_ROUND_STEPS <= u64::MAX ==>
                #[trigger] runner.round_capacity(rounds),
    {
        Self::bootstrap(false)
    }

    pub(crate) open spec fn has_bootstrap_members(state: SpecState) -> bool {
        forall |id: HostID| #[trigger] state.is_member(id) == (id.value < BOOTSTRAP_SIZE)
    }

    fn bootstrap(repair_predecessor: bool) -> (runner: Self)
        ensures
            runner.model().init(), runner.actions().len() == 0, runner.valid(),
            Self::has_bootstrap_members(runner.model()),
            runner.round_boundary(), runner.round_capacity(1),
            forall |rounds: nat| rounds * progress::MAX_ROUND_STEPS <= u64::MAX ==>
                #[trigger] runner.round_capacity(rounds),
            repair_predecessor ==> !runner.model().is_ideal(),
    {
        let a = HostID::new(0);
        let b = HostID::new(1);
        let c = HostID::new(2);
        let d = HostID::new(3);
        proof {
            assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
            HostID::from_in_range(0);
            HostID::from_in_range(1);
            HostID::from_in_range(2);
            HostID::from_in_range(3);
        }
        let runner = Self::with_predecessors([d, if repair_predecessor { d } else { a }, b, c]);
        proof {
            if repair_predecessor {
                runner.model().skipped_predecessor_is_not_ideal(b, a);
            }
        }
        runner
    }

    /// Starts maintenance with any in-range predecessor pointers, including absent peers.
    pub(crate) fn with_predecessors(predecessors: [HostID; BOOTSTRAP_SIZE]) -> (runner: Self)
        requires forall |i: int| 0 <= i < BOOTSTRAP_SIZE ==> (#[trigger] predecessors@[i]).well_formed(),
        ensures
            runner.model().init(), runner.actions().len() == 0, runner.valid(),
            runner.execution().states == seq![runner.model()],
            Self::has_bootstrap_members(runner.model()),
            runner.round_boundary(), runner.round_capacity(1),
            forall |rounds: nat| rounds * progress::MAX_ROUND_STEPS <= u64::MAX ==>
                #[trigger] runner.round_capacity(rounds),
            forall |id: HostID| #[trigger] runner.model().is_member(id) ==>
                runner.model().host_states.index(id).predecessor == predecessors@[id.value as int],
    {
        let a = HostID::new(0);
        let b = HostID::new(1);
        let c = HostID::new(2);
        let d = HostID::new(3);
        let first = HostState::new(a, [b, c, d], predecessors[0]);
        let second = HostState::new(b, [c, d, a], predecessors[1]);
        let third = HostState::new(c, [d, a, b], predecessors[2]);
        let fourth = HostState::new(d, [a, b, c], predecessors[3]);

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
            assert forall |id: HostID| #[trigger] state.is_member(id) == (id.value < BOOTSTRAP_SIZE) by {
                if id.value < BOOTSTRAP_SIZE {
                    assert(id == a || id == b || id == c || id == d);
                }
            };
        }
        let runner = Self { driver, next_host: 0, queue: Vec::new(), immediate_reply: None };
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert forall |id: HostID| #[trigger] runner.model().is_member(id) implies
                runner.model().host_states.index(id).successors == progress::clockwise(id) by {
                assert(id == a || id == b || id == c || id == d);
            };
            runner.bootstrap_round_ready();
        }
        runner
    }

    fn remove_work(&mut self, position: usize)
        requires old(self).valid(), position < old(self).queue@.len(),
        ensures
            final(self).valid(),
            final(self).driver == old(self).driver,
            final(self).next_host == old(self).next_host,
            final(self).immediate_reply == old(self).immediate_reply,
            final(self).queue@ == old(self).queue@.remove(position as int),
    {
        let ghost queue = self.queue@;
        self.queue.remove(position);
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert forall |i: int| 0 <= i < self.queue@.len() implies
                #[trigger] self.queue@[i].valid_for(self.driver.sent_packets()) by {
                let prior = if i < position { i } else { i + 1 };
                assert(self.queue@[i] == queue[prior]);
            };
        }
    }

    fn schedule_send(&mut self, sent_index: usize)
        requires
            old(self).valid(),
            old(self).immediate_reply.is_none(),
            sent_index < old(self).driver.sent_packets().len(),
            old(self).driver.delivery_has_current_reply(Event::Deliver { sent_index }),
        ensures
            final(self).valid(),
            final(self).driver == old(self).driver,
            final(self).next_host == old(self).next_host,
            final(self).schedule_added(old(self).queue@, sent_index),
    {
        let packet = self.driver.sent_packet(sent_index);
        if matches!(packet.msg, Message::StabilizeFromSuccessorReply { .. }
            | Message::StabilizeFromPredecessorReply { .. })
        {
            self.immediate_reply = Some(sent_index);
            assert(packet.model().stabilization_reply().is_some());
            return;
        }
        assert(packet.model().stabilization_reply().is_none());
        broadcast use vstd::seq::group_seq_axioms;
        self.queue.push(Work::Deliver { sent_index });
        let timer = RequestTimer::for_packet(packet);
        if let Some(timer) = timer {
            self.queue.push(Work::Timeout(timer));
            assert(self.queue@.take(old(self).queue@.len() as int) =~= old(self).queue@);
            assert(self.queue@[old(self).queue@.len() as int] == Work::Deliver { sent_index });
            assert(self.queue@[old(self).queue@.len() as int + 1] == Work::Timeout(timer));
            assert(Self::timer_matches(timer, packet));
        }
        assert(self.schedule_added(old(self).queue@, sent_index));
    }

    spec fn timer_matches(timer: RequestTimer, packet: Packet) -> bool {
        timer.host == packet.src && timer.peer == packet.dst
            && packet.model().query_id() == Some(timer.request_id as nat)
    }

    spec fn schedule_added(&self, queue: Seq<Work>, index: usize) -> bool {
        let packet = self.driver.sent_packets()[index as int];
        if packet.model().stabilization_reply().is_some() {
            self.immediate_reply == Some(index) && self.queue@ == queue
        } else {
            self.immediate_reply.is_none() && if packet.model().query_id().is_some() {
                self.queue@.len() == queue.len() + 2
                    && self.queue@.take(queue.len() as int) == queue
                    && self.queue@[queue.len() as int] == Work::Deliver { sent_index: index }
                    && (self.queue@[queue.len() as int + 1] matches Work::Timeout(timer)
                        && Self::timer_matches(timer, packet))
            } else {
                self.queue@ == queue.push(Work::Deliver { sent_index: index })
            }
        }
    }

    spec fn retired(&self, index: int) -> bool {
        self.queue@[index] matches Work::Timeout(timer) && !self.driver.timer_current(timer)
    }

    spec fn eligible(&self, index: int) -> Option<(HostID, Event)> {
        match self.queue@[index] {
            Work::Deliver { sent_index } => {
                let packet = self.driver.sent_packets()[sent_index as int];
                if self.driver.deferred(packet) { None }
                else { Some((packet.dst, Event::Deliver { sent_index })) }
            },
            Work::Timeout(timer) => {
                if self.driver.timer_current(timer) && !self.model().is_member(timer.peer) {
                    Some((timer.host, Event::Timeout { request_id: timer.request_id }))
                } else { None }
            },
        }
    }

    spec fn planned_work(&self, retired: nat) -> Option<(usize, HostID, Event)> {
        if retired == self.queue@.len() {
            None
        } else if let Some((id, event)) = self.eligible(retired as int) {
            Some((0, id, event))
        } else if let Some((id, event)) = self.eligible(retired as int + 1) {
            Some((1, id, event))
        } else {
            None
        }
    }

    /// The scan can remove a retired prefix and skip one waiting entry.
    spec fn scan_plan(&self, retired: nat) -> bool {
        retired <= self.queue@.len()
            && (forall |i: int| 0 <= i < retired ==> #[trigger] self.retired(i))
            && (retired < self.queue@.len() ==> (
                self.eligible(retired as int).is_some()
                    || (!self.retired(retired as int) && retired + 1 < self.queue@.len()
                        && self.eligible(retired as int + 1).is_some())
            ))
    }

    /// Selects the oldest eligible work. Retired timers can be removed
    /// without a protocol step because their request is no longer outstanding.
    fn next_work(&mut self, Ghost(retired): Ghost<nat>) -> (selection: Option<(usize, HostID, Event)>)
        requires old(self).valid(),
        ensures
            final(self).valid(),
            final(self).driver == old(self).driver,
            final(self).next_host == old(self).next_host,
            final(self).immediate_reply == old(self).immediate_reply,
            old(self).scan_plan(retired) ==> (
                final(self).queue@ == old(self).queue@.skip(retired as int)
                    && selection == old(self).planned_work(retired)
            ),
            match selection {
                Some((position, _, event)) => position < final(self).queue@.len()
                    && final(self).driver.delivery_has_current_reply(event),
                None => true,
            },
    {
        let mut position = 0;
        let ghost mut removed = 0nat;
        while position < self.queue.len()
            invariant
                self.valid(),
                self.driver == old(self).driver,
                self.next_host == old(self).next_host,
                position <= self.queue@.len(),
                self.immediate_reply == old(self).immediate_reply,
                old(self).scan_plan(retired) ==> (
                    removed <= retired && position <= 1
                        && (position == 1 ==> removed == retired
                            && old(self).planned_work(retired) matches Some((1, _, _)))
                        && (removed < retired ==> position == 0)
                        && self.queue@ == old(self).queue@.skip(removed as int)
                ),
            decreases self.queue@.len() - position,
        {
            assert(self.queue@[position as int].valid_for(self.driver.sent_packets()));
            proof {
                broadcast use vstd::seq::group_seq_axioms;
                if old(self).scan_plan(retired) {
                    assert(self.queue@[0] == old(self).queue@[removed as int]);
                    if removed < retired {
                        assert(old(self).retired(removed as int));
                        assert(self.retired(0));
                    } else {
                        assert(self.queue@[position as int] == old(self).queue@[retired as int + position]);
                        assert(self.eligible(position as int) == old(self).eligible(retired as int + position));
                        assert(!self.retired(position as int));
                    }
                }
            }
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
                        assert(old(self).scan_plan(retired) ==> removed < retired);
                        self.remove_work(position);
                        proof {
                            broadcast use vstd::seq::group_seq_axioms;
                            if old(self).scan_plan(retired) {
                                assert(self.queue@ =~= old(self).queue@.skip((removed + 1) as int));
                            }
                            removed = removed + 1;
                        }
                        continue;
                    },
                    TimerStatus::Waiting => {},
                },
            }
            assert(old(self).scan_plan(retired) ==> position == 0 && removed == retired);
            position += 1;
        }
        None
    }

    /// Delivers a just-sent stabilization reply before any other event.
    /// Otherwise runs queued work or gives the next host a stabilization turn.
    pub(crate) fn step(&mut self) -> (result: Result<Outcome, CounterExhausted>)
        requires old(self).valid(),
        ensures
            final(self).valid(),
            final(self).model().next_non_join_with_current_replies(old(self).model()),
            ({
                let before = old(self).actions();
                let action = final(self).actions()[before.len() as int];
                final(self).actions() == before.push(action)
                    && final(self).model().next_with_action(old(self).model(), action)
                    && action.has_valid_origin(before.len(), |t: nat| before[t as int])
            }),
    {
        let (_, _, result) = self.step_recorded(Ghost(0nat));
        result
    }

    spec fn after_selection(
        &self, queue: Seq<Work>, next_host: usize, result: Result<Outcome, CounterExhausted>,
    ) -> bool {
        self.next_host == next_host && match result {
            Ok(Outcome::Applied { sent_index: Some(index) }) => self.schedule_added(queue, index),
            _ => self.queue@ == queue && self.immediate_reply.is_none(),
        }
    }

    fn step_recorded(&mut self, Ghost(retired): Ghost<nat>) -> (record: (HostID, Event, Result<Outcome, CounterExhausted>))
        requires old(self).valid(),
        ensures
            final(self).valid(),
            final(self).model().same_membership(old(self).model()),
            !matches!(record.2, Ok(Outcome::Applied { .. })) ==> final(self).model() == old(self).model(),
            final(self).actions().take(old(self).actions().len() as int) == old(self).actions(),
            final(self).driver.completes(&old(self).driver, record.0, record.1, record.2),
            final(self).driver.sent_packets().take(old(self).driver.sent_packets().len() as int) == old(self).driver.sent_packets(),
            match record.2 {
                Ok(Outcome::Applied { sent_index: Some(index) }) =>
                    index == old(self).driver.sent_packets().len()
                        && final(self).driver.sent_packets().len() == index + 1
                        && final(self).driver.send_origins() == old(self).driver.send_origins().push(old(self).actions().len()),
                _ => final(self).driver.sent_packets() == old(self).driver.sent_packets()
                    && final(self).driver.send_origins() == old(self).driver.send_origins(),
            },
            match old(self).immediate_reply {
                Some(index) => record.1 == (Event::Deliver { sent_index: index })
                    && record.0 == old(self).driver.sent_packets()[index as int].dst
                    && (record.2 is Ok ==> final(self).after_selection(
                        old(self).queue@, old(self).next_host, record.2,
                    )),
                None => old(self).scan_plan(retired) ==> {
                    let queue = old(self).queue@.skip(retired as int);
                    if queue.len() == 0 {
                        record.1 is Stabilize && record.0.value == old(self).next_host
                            && (record.2 is Ok ==> final(self).after_selection(
                                queue, ((old(self).next_host + 1) % (BOOTSTRAP_SIZE as int)) as usize, record.2,
                            ))
                    } else {
                        let (position, id, event) = old(self).planned_work(retired).unwrap();
                        record.0 == id && record.1 == event
                            && (record.2 is Ok ==> final(self).after_selection(
                                queue.remove(position as int), old(self).next_host, record.2,
                            ))
                    }
                },
            },
            final(self).model().next_non_join_with_current_replies(old(self).model()),
            ({
                let before = old(self).actions();
                let action = final(self).actions()[before.len() as int];
                final(self).actions() == before.push(action)
                    && final(self).model().next_with_action(old(self).model(), action)
                    && action.has_valid_origin(before.len(), |t: nat| before[t as int])
                    && record.1.labels(record.2, record.0, action, old(self).driver.send_origins())
                    && action.sent_packet().is_some()
                        == matches!(record.2, Ok(Outcome::Applied { sent_index: Some(_) }))
                    && match record.2 {
                        Ok(Outcome::Applied { sent_index: Some(index) }) =>
                            final(self).driver.send_origins()[index as int] == before.len(),
                        _ => true,
                    }
            }),
    {
        let immediate_reply = self.immediate_reply;
        let (position, id, event) = if let Some(index) = immediate_reply {
            let packet = self.driver.sent_packet(index);
            (None, packet.dst, Event::Deliver { sent_index: index })
        } else {
            match self.next_work(Ghost(retired)) {
                Some((position, id, event)) => (Some(position), id, event),
                None => {
                    proof {
                        assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
                        HostID::from_in_range(self.next_host as u64);
                    }
                    (None, HostID::new(self.next_host as u64), Event::Stabilize)
                },
            }
        };
        let ghost sent = self.driver.sent_packets();
        let ghost queue = self.queue@;
        let ghost before = self.driver.model();
        assert(self.driver.delivery_has_current_reply(event));
        let result = self.driver.step(id, event);
        assert(self.actions().take(old(self).actions().len() as int) =~= old(self).actions()) by {
            broadcast use vstd::seq::group_seq_axioms;
        };
        // An error records a stutter, so the reserved reply stays current for a retry.
        if result.is_ok() {
            self.immediate_reply = None;
        }
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert forall |i: int| 0 <= i < self.queue@.len() implies
                #[trigger] self.queue@[i].valid_for(self.driver.sent_packets()) by {
                assert(queue[i].valid_for(sent));
            };
            if result is Err {
                assert(self.driver.model() == before);
            }
        }
        assert(self.valid());
        if result.is_ok() {
            if let Some(position) = position {
                self.remove_work(position);
            } else if immediate_reply.is_none() {
                self.next_host = (self.next_host + 1) % BOOTSTRAP_SIZE;
            }
            if let Ok(Outcome::Applied { sent_index: Some(index) }) = result {
                self.schedule_send(index);
            }
        }
        (id, event, result)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Driver, Event, HostState, Outcome, RequestTimer, Runner, Work, BOOTSTRAP_SIZE};
    use crate::{implementation::Message, ring::HostID};
    use std::collections::HashMap;

    fn runner_with_reply_before_ready_timeout(
        query_predecessor: bool,
        requester_counter: u64,
    ) -> (Runner, usize) {
        let host = |id, successors: [u64; 3], predecessor| {
            HostState::new(HostID::new(id), successors.map(HostID::new), HostID::new(predecessor))
        };
        let mut requester = if query_predecessor {
            host(0, [4, 6, 2], 6)
        } else {
            host(0, [2, 4, 6], 6)
        };
        requester.next_request_id = requester_counter;
        let mut driver = Driver::new(HashMap::from([
            (0, requester),
            (2, host(2, [3, 4, 6], 0)),
            (4, host(4, [6, 0, 2], 2)),
            (6, host(6, [0, 2, 4], 4)),
        ]));
        // Host 2 has a ready timeout that would remove dead host 3 from its list.
        assert!(matches!(driver.step(HostID::new(2), Event::Stabilize).unwrap(),
            Outcome::Applied { sent_index: Some(0) }));
        assert!(matches!(driver.step(HostID::new(0), Event::Stabilize).unwrap(),
            Outcome::Applied { sent_index: Some(1) }));
        let request = if query_predecessor {
            assert!(matches!(driver.step(HostID::new(4), Event::Deliver { sent_index: 1 }).unwrap(),
                Outcome::Applied { sent_index: Some(2) }));
            assert!(matches!(driver.step(HostID::new(0), Event::Deliver { sent_index: 2 }).unwrap(),
                Outcome::Applied { sent_index: Some(3) }));
            assert!(matches!(driver.sent_packet(3).msg, Message::StabilizeFromPredecessorReq { .. }));
            3
        } else {
            1
        };
        let timer = RequestTimer::for_packet(driver.sent_packet(0)).unwrap();
        (Runner {
            driver,
            next_host: 1,
            queue: vec![Work::Deliver { sent_index: request }, Work::Timeout(timer)],
            immediate_reply: None,
        }, request + 1)
    }

    #[test]
    fn stabilization_replies_run_before_a_timeout_that_would_stale_the_snapshot() {
        for query_predecessor in [false, true] {
            let (mut runner, reply_index) = runner_with_reply_before_ready_timeout(query_predecessor, 0);
            assert!(matches!(runner.step().unwrap(),
                Outcome::Applied { sent_index: Some(index) } if index == reply_index));
            match runner.driver.sent_packet(reply_index).msg {
                Message::StabilizeFromSuccessorReply { succ_list, .. } if !query_predecessor =>
                    assert_eq!(succ_list[0].value, 3),
                Message::StabilizeFromPredecessorReply { succ_list, .. } if query_predecessor =>
                    assert_eq!(succ_list[0].value, 3),
                _ => panic!("unexpected stabilization reply"),
            }

            assert!(matches!(runner.step().unwrap(),
                Outcome::Applied { sent_index: Some(index) } if index == reply_index + 1));
            let trigger = runner.driver.sent_packet(reply_index + 1);
            assert!(matches!(trigger.msg, Message::RectifyTrigger { .. }));
            assert_eq!(trigger.src.value, 0);
            assert_eq!(trigger.dst.value, 2);
            assert_eq!(runner.next_host, 1);

            assert!(matches!(runner.step().unwrap(),
                Outcome::Applied { sent_index: Some(index) } if index == reply_index + 2));
            let retry = runner.driver.sent_packet(reply_index + 2);
            assert_eq!(retry.src.value, 2);
            assert_eq!(retry.dst.value, 4);
        }
    }

    #[test]
    fn exhausted_reply_keeps_priority_over_a_ready_timeout() {
        let (mut runner, reply_index) = runner_with_reply_before_ready_timeout(false, u64::MAX - 1);
        assert!(matches!(runner.step().unwrap(),
            Outcome::Applied { sent_index: Some(index) } if index == reply_index));
        for _ in 0..2 {
            assert!(runner.step().is_err());
            assert_eq!(runner.immediate_reply, Some(reply_index));
            assert!(matches!(runner.queue.as_slice(), [Work::Timeout(_)]));
            assert_eq!(runner.next_host, 1);
        }
    }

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
        runner.schedule_send(2);
        runner.schedule_send(3);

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
        assert!(runner.next_work(vstd::prelude::Ghost::assume_new()).is_none());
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
            immediate_reply: None,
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
