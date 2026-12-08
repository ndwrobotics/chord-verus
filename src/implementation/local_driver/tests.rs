use super::{Event, LocalDriver, Outcome};
use crate::{
    hosts::R,
    implementation::{CounterExhausted, DiscardReason, HostState, Message},
    ring::{between_exec, HostID},
};
use std::collections::HashMap;

#[test]
fn driver_delivers_only_packets_in_history() {
    let owner = HostID::new(10);
    let successor = HostID::new(20);
    let host = HostState::new(owner, [20, 30, 35].map(HostID::new), HostID::new(5));
    let peer = HostState::new(successor, [30, 40, 10].map(HostID::new), owner);
    let mut driver = LocalDriver::new(HashMap::from([(10, host), (20, peer)]));

    assert!(matches!(
        driver
            .step(successor, Event::Deliver { sent_index: 0 })
            .unwrap(),
        Outcome::Ignored
    ));
    assert!(matches!(
        driver.step(owner, Event::Stabilize).unwrap(),
        Outcome::Applied {
            sent_index: Some(0)
        }
    ));
    assert!(matches!(
        driver
            .step(owner, Event::Deliver { sent_index: 0 })
            .unwrap(),
        Outcome::Ignored
    ));
    assert_eq!(driver.history.len(), 1);
    assert!(matches!(
        driver
            .step(successor, Event::Deliver { sent_index: 0 })
            .unwrap(),
        Outcome::Applied {
            sent_index: Some(1)
        }
    ));
    assert!(matches!(
        driver
            .step(owner, Event::Deliver { sent_index: 1 })
            .unwrap(),
        Outcome::Applied {
            sent_index: Some(2)
        }
    ));
    assert!(matches!(
        driver
            .step(owner, Event::Deliver { sent_index: 1 })
            .unwrap(),
        Outcome::Discarded(DiscardReason::StaleReply)
    ));
    assert_eq!(driver.history.len(), 3);
    assert_eq!(
        driver.hosts[&10].successors.map(|id| id.value),
        [20, 30, 40]
    );
}

#[test]
fn driver_applies_rectification_without_appending_to_history() {
    let [candidate, owner, predecessor] = [10, 20, 5].map(HostID::new);
    let host = HostState::new(owner, [30, 40, 50].map(HostID::new), predecessor);
    let notifying_host = HostState::new(candidate, [20, 30, 40].map(HostID::new), predecessor);
    let peer = HostState::new(predecessor, [10, 20, 30].map(HostID::new), HostID::new(50));
    let mut driver = LocalDriver::new(HashMap::from([(10, notifying_host), (20, host), (5, peer)]));

    assert!(matches!(
        driver.step(candidate, Event::Stabilize).unwrap(),
        Outcome::Applied {
            sent_index: Some(0)
        }
    ));
    for (sent_index, receiver) in [owner, candidate, owner, predecessor]
        .into_iter()
        .enumerate()
    {
        let outcome = driver
            .step(receiver, Event::Deliver { sent_index })
            .unwrap();
        assert!(
            matches!(outcome, Outcome::Applied { sent_index: Some(index) } if index == sent_index + 1)
        );
    }

    assert!(matches!(
        driver
            .step(owner, Event::Deliver { sent_index: 4 })
            .unwrap(),
        Outcome::Applied { sent_index: None }
    ));
    assert_eq!(driver.hosts[&20].predecessor.value, candidate.value);
    assert!(driver.hosts[&20].pending_request.is_none());
    assert_eq!(driver.history.len(), 5);
    assert!(matches!(
        driver
            .step(owner, Event::Deliver { sent_index: 4 })
            .unwrap(),
        Outcome::Discarded(DiscardReason::StaleReply)
    ));
    assert!(matches!(
        driver
            .step(owner, Event::Deliver { sent_index: 2 })
            .unwrap(),
        Outcome::Discarded(DiscardReason::DuplicateRectifyTrigger)
    ));
    assert_eq!(driver.history.len(), 5);
}

#[test]
fn driver_rolls_back_a_successor_timeout_when_the_counter_is_exhausted() {
    let owner = HostID::new(10);
    let host = HostState {
        next_request_id: u64::MAX - 1,
        ..HostState::new(owner, [20, 30, 40].map(HostID::new), HostID::new(5))
    };
    let mut driver = LocalDriver::new(HashMap::from([(10, host)]));
    assert!(matches!(
        driver.step(owner, Event::Stabilize).unwrap(),
        Outcome::Applied {
            sent_index: Some(0)
        }
    ));

    let request_id = u64::MAX - 1;
    assert!(matches!(
        driver.step(owner, Event::Timeout { request_id }),
        Err(CounterExhausted)
    ));
    let waiting = &driver.hosts[&10];
    assert_eq!(waiting.successors.map(|id| id.value), [20, 30, 40]);
    assert_eq!(waiting.next_request_id, u64::MAX);
    assert!(matches!(
        waiting.pending_request,
        Some((peer, Message::StabilizeFromSuccessorReq { request_id: pending_id }))
            if peer.value == 20 && pending_id == request_id
    ));
    assert_eq!(driver.history.len(), 1);
}


#[test]
fn driver_checks_host_and_system_failure_guards() {
    let mut driver = LocalDriver::bootstrap();
    let [contact, joining] = [0, 5].map(HostID::new);

    // Removing a bootstrap member would leave too few principals.
    assert!(matches!(driver.step(contact, Event::Fail).unwrap(), Outcome::Ignored));
    assert!(matches!(
        driver.step(joining, Event::Register).unwrap(),
        Outcome::Applied { sent_index: None }
    ));
    assert!(matches!(driver.step(joining, Event::Register).unwrap(), Outcome::Ignored));

    // An inactive registration has no valid successor list for a Fail step.
    assert!(matches!(driver.step(joining, Event::Fail).unwrap(), Outcome::Ignored));
    assert!(matches!(
        driver.step(joining, Event::Join { contact }).unwrap(),
        Outcome::Applied { sent_index: None }
    ));
    assert!(driver.hosts[&joining.value].is_live);
    assert!(matches!(
        driver.step(joining, Event::Fail).unwrap(),
        Outcome::Applied { sent_index: None }
    ));
    assert!(!driver.hosts[&joining.value].is_live);
    assert!(matches!(
        driver.step(joining, Event::Fail).unwrap(),
        Outcome::Applied { sent_index: None }
    ));
    assert!(driver.hosts[&contact.value].is_live);
    assert!(driver.history.is_empty());
}

#[test]
fn driver_rejects_failure_that_strands_a_survivor() {
    let mut hosts = HashMap::new();
    for (owner, successors) in [
        (0, [1, 2, 10]),
        (10, [20, 30, 40]),
        (20, [30, 40, 50]),
        (30, [40, 50, 0]),
        (40, [50, 0, 20]),
        (50, [0, 20, 30]),
    ] {
        hosts.insert(
            owner,
            HostState::new(HostID::new(owner), successors.map(HostID::new), HostID::new(0)),
        );
    }
    let mut driver = LocalDriver::new(hosts);
    let removed = HostID::new(10);

    // Five principals would survive, but position zero would lose its only live successor.
    assert!(matches!(driver.step(removed, Event::Fail).unwrap(), Outcome::Ignored));
    assert!(driver.hosts[&removed.value].is_live);
    assert!(driver.history.is_empty());
}

#[test]
fn driver_discards_a_matching_reply_with_a_stale_snapshot() {
    let [owner, successor] = [10, 20].map(HostID::new);
    let host = HostState::new(owner, [20, 40, 50].map(HostID::new), successor);
    let peer = HostState::new(successor, [30, 40, 50].map(HostID::new), owner);
    let mut driver = LocalDriver::new(HashMap::from([(10, host), (20, peer)]));

    assert!(matches!(
        driver.step(owner, Event::Stabilize).unwrap(),
        Outcome::Applied { sent_index: Some(0) }
    ));
    assert!(matches!(
        driver.step(successor, Event::Deliver { sent_index: 0 }).unwrap(),
        Outcome::Applied { sent_index: Some(1) }
    ));
    assert!(matches!(
        driver.step(successor, Event::Stabilize).unwrap(),
        Outcome::Applied { sent_index: Some(2) }
    ));
    assert!(matches!(
        driver.step(successor, Event::Timeout { request_id: 0 }).unwrap(),
        Outcome::Applied { sent_index: Some(3) }
    ));
    assert_eq!(driver.hosts[&20].successors.map(|id| id.value), [40, 50, 51]);

    // The reply in flight still carries the old snapshot [30, 40, 50].
    assert!(matches!(
        driver.step(owner, Event::Deliver { sent_index: 1 }).unwrap(),
        Outcome::Discarded(DiscardReason::ObsoleteStabilizationReply)
    ));
    assert_eq!(driver.hosts[&10].successors.map(|id| id.value), [20, 40, 50]);
    assert!(driver.hosts[&10].pending_request.is_some());
    assert_eq!(driver.history.len(), 4);

    // The same request delivered again produces a current reply.
    assert!(matches!(
        driver.step(successor, Event::Deliver { sent_index: 0 }).unwrap(),
        Outcome::Applied { sent_index: Some(4) }
    ));
    assert!(matches!(
        driver.step(owner, Event::Deliver { sent_index: 4 }).unwrap(),
        Outcome::Applied { sent_index: Some(5) }
    ));
    assert!(driver.hosts[&10].pending_request.is_none());
    assert_eq!(driver.hosts[&10].successors.map(|id| id.value), [20, 40, 50]);
}

fn stabilize_and_drain(driver: &mut LocalDriver, member: HostID) {
    let mut outcome = driver.step(member, Event::Stabilize).unwrap();
    assert!(matches!(outcome, Outcome::Applied { sent_index: Some(_) }));
    for _ in 0..16 {
        let Outcome::Applied { sent_index: Some(sent_index) } = outcome else {
            assert!(matches!(outcome, Outcome::Applied { sent_index: None }));
            return;
        };
        let packet = driver.history[sent_index];
        outcome = if driver.hosts[&packet.dst.value].is_live {
            driver.step(packet.dst, Event::Deliver { sent_index }).unwrap()
        } else {
            let request_id = match packet.msg {
                Message::StabilizeFromSuccessorReq { request_id }
                | Message::StabilizeFromPredecessorReq { request_id }
                | Message::RectifyRequest { request_id, .. } => request_id,
                _ => panic!("expected a query to the departed peer"),
            };
            driver.step(packet.src, Event::Timeout { request_id }).unwrap()
        };
    }
    panic!("maintenance exceeded the test scheduler's 16-call budget");
}

fn assert_ideal_ring(driver: &LocalDriver, ordered_members: &[u64]) {
    assert_eq!(driver.hosts.values().filter(|host| host.is_live).count(), ordered_members.len());
    for (i, id) in ordered_members.iter().enumerate() {
        let count = ordered_members.len();
        let host = &driver.hosts[id];
        assert!(host.is_live);
        assert_eq!(host.predecessor.value, ordered_members[(i + count - 1) % count]);
        assert_eq!(
            host.successors.map(|successor| successor.value),
            [1, 2, 3].map(|offset| ordered_members[(i + offset) % count]),
        );
    }
}

fn assert_key_owner(driver: &LocalDriver, start: u64, key: u64, expected: u64) {
    let start = HostID::new(start);
    let key = HostID::new(key);
    let router = driver.snapshot_router();
    assert_eq!(
        driver.lookup(start, key).map(|owner| owner.value),
        Some(expected),
    );
    assert_eq!(
        router.lookup(start, key).map(|owner| owner.value),
        Some(expected),
    );
}

#[test]
fn bounded_service_repairs_the_ring_after_join_and_failure() {
    let mut driver = LocalDriver::bootstrap();
    assert_key_owner(&driver, 30, 5, 10);
    assert_key_owner(&driver, 30, 10, 10);
    let [contact, joining, departing] = [0, 5, 10].map(HostID::new);
    driver.step(joining, Event::Register).unwrap();
    assert!(matches!(
        driver.step(joining, Event::Join { contact }).unwrap(),
        Outcome::Applied { sent_index: None }
    ));

    let joined = [0, 5, 10, 20, 30];
    for _ in 0..3 {
        for member in joined.map(HostID::new) {
            stabilize_and_drain(&mut driver, member);
        }
    }
    assert_ideal_ring(&driver, &joined);
    assert_key_owner(&driver, 30, 5, 5);
    assert_key_owner(&driver, 30, 10, 10);
    assert!(matches!(
        driver.step(departing, Event::Fail).unwrap(),
        Outcome::Applied { sent_index: None }
    ));
    assert!(!driver.hosts[&10].is_live);
    assert_eq!(driver.hosts[&5].successors[0].value, 10);
    assert_eq!(driver.hosts[&20].predecessor.value, 10);

    let remaining = [0, 5, 20, 30];
    for _ in 0..3 {
        for member in remaining.map(HostID::new) {
            stabilize_and_drain(&mut driver, member);
        }
    }
    assert_ideal_ring(&driver, &remaining);
    assert_key_owner(&driver, 30, 10, 20);
}

#[test]
fn equal_call_rates_can_leave_a_requested_packet_unserved() {
    let mut driver = LocalDriver::bootstrap();
    let members = [0, 10, 20, 30].map(HostID::new);
    for member in members {
        assert!(matches!(
            driver.step(member, Event::Stabilize).unwrap(),
            Outcome::Applied { sent_index: Some(_) }
        ));
    }
    for _ in 0..10 {
        for member in members {
            assert!(matches!(driver.step(member, Event::Stabilize).unwrap(), Outcome::Ignored));
            assert!(matches!(
                driver.step(member, Event::Timeout { request_id: 0 }).unwrap(),
                Outcome::Ignored
            ));
        }
    }
    assert_eq!(driver.history.len(), members.len());
    assert!(driver.hosts.values().all(|host| host.pending_request.is_some()));
}

#[test]
fn late_first_notification_from_departed_sender_can_break_an_ideal_ring() {
    let mut driver = LocalDriver::bootstrap();
    let [contact, departing, recipient] = [0, 5, 10].map(HostID::new);
    driver.step(departing, Event::Register).unwrap();
    assert!(matches!(
        driver.step(departing, Event::Join { contact }).unwrap(),
        Outcome::Applied { sent_index: None }
    ));
    for (index, (id, event)) in [
        (departing, Event::Stabilize),
        (recipient, Event::Deliver { sent_index: 0 }),
        (departing, Event::Deliver { sent_index: 1 }),
    ].into_iter().enumerate() {
        assert!(matches!(
            driver.step(id, event).unwrap(),
            Outcome::Applied { sent_index: Some(sent) } if sent == index
        ));
    }
    let old_notify = 2;
    assert!(matches!(driver.history[old_notify].msg, Message::RectifyTrigger { .. }));
    assert!(matches!(
        driver.step(departing, Event::Fail).unwrap(),
        Outcome::Applied { sent_index: None }
    ));

    let remaining = [0, 10, 20, 30];
    for _ in 0..10 {
        for member in remaining.map(HostID::new) {
            stabilize_and_drain(&mut driver, member);
        }
    }
    assert_ideal_ring(&driver, &remaining);

    let first = driver.history.len();
    for (id, sent_index) in [(recipient, old_notify), (contact, first), (recipient, first + 1)] {
        assert!(matches!(
            driver.step(id, Event::Deliver { sent_index }).unwrap(),
            Outcome::Applied { .. }
        ));
    }
    assert_eq!(driver.hosts[&10].predecessor.value, departing.value);
    assert!(!driver.hosts[&departing.value].is_live);
}

/// Drives a reachable seven-member ring and leaves node 0 with its pre-insert
/// list while the other members have converged around the inserted 5, 6, 7.
fn stale_origin_ring() -> LocalDriver {
    let mut driver = LocalDriver::bootstrap();
    let [zero, five, six, seven, ten, twenty, thirty] = [0, 5, 6, 7, 10, 20, 30].map(HostID::new);
    driver.step(five, Event::Register).unwrap();
    assert!(matches!(
        driver.step(five, Event::Join { contact: zero }).unwrap(),
        Outcome::Applied { sent_index: None }
    ));
    for _ in 0..3 {
        for member in [zero, five, ten, twenty, thirty] {
            stabilize_and_drain(&mut driver, member);
        }
    }
    for (id, contact) in [(six, five), (seven, six)] {
        driver.step(id, Event::Register).unwrap();
        assert!(matches!(
            driver.step(id, Event::Join { contact }).unwrap(),
            Outcome::Applied { sent_index: None }
        ));
    }
    for _ in 0..3 {
        for member in [five, six, seven, ten, twenty, thirty] {
            stabilize_and_drain(&mut driver, member);
        }
    }
    assert_eq!(driver.hosts[&0].successors.map(|id| id.value), [5, 10, 20]);
    assert_eq!(driver.hosts[&5].successors.map(|id| id.value), [6, 7, 10]);
    assert_eq!(driver.hosts[&6].successors.map(|id| id.value), [7, 10, 20]);
    assert_eq!(driver.hosts[&7].successors.map(|id| id.value), [10, 20, 30]);
    driver
}

/// Zave's principal predicate over the executable state.
fn is_principal(driver: &LocalDriver, candidate: HostID) -> bool {
    driver.hosts.get(&candidate.value).is_some_and(|host| host.is_live)
        && driver.hosts.values().filter(|host| host.is_live).all(|host| {
            let list: Vec<HostID> = std::iter::once(host.id).chain(host.successors).collect();
            (0..list.len() - 1).all(|i| !between_exec(list[i], candidate, list[i + 1]))
        })
}

/// Both conjuncts of Zave's invariant, evaluated on the driver's host map.
fn assert_ring_invariant(driver: &LocalDriver) {
    for host in driver.hosts.values().filter(|host| host.is_live) {
        assert!(
            host.successors
                .iter()
                .any(|id| driver.hosts.get(&id.value).is_some_and(|peer| peer.is_live)),
            "live member {} lost every live successor",
            host.id.value,
        );
    }
    let principals = driver
        .hosts
        .values()
        .filter(|host| host.is_live)
        .map(|host| host.id)
        .filter(|id| is_principal(driver, *id))
        .count();
    assert!(principals >= R + 1, "only {principals} principals");
}

/// Starts a stabilization and records the sender's reply without delivering it.
fn delayed_reply(driver: &mut LocalDriver, origin: HostID, sender: HostID) -> (usize, usize) {
    let request = driver.history.len();
    assert!(matches!(
        driver.step(origin, Event::Stabilize).unwrap(),
        Outcome::Applied { sent_index: Some(index) } if index == request
    ));
    assert!(matches!(
        driver.step(sender, Event::Deliver { sent_index: request }).unwrap(),
        Outcome::Applied { sent_index: Some(index) } if index == request + 1
    ));
    (request, request + 1)
}

#[test]
fn obsolete_successor_reply_after_sender_changes_its_list_is_a_stutter() {
    let [zero, five, six] = [0, 5, 6].map(HostID::new);
    let mut driver = stale_origin_ring();
    assert_ring_invariant(&driver);

    let request_id = driver.hosts[&zero.value].next_request_id;
    let (request, reply) = delayed_reply(&mut driver, zero, five);
    assert!(matches!(
        driver.history[reply].msg,
        Message::StabilizeFromSuccessorReply { request_id: id, succ_list, .. }
            if id == request_id && succ_list.map(|id| id.value) == [6, 7, 10]
    ));

    // 6 fails, then 5 rotates away from it: [6, 7, 10] becomes [7, 10, 11].
    assert!(matches!(
        driver.step(six, Event::Fail).unwrap(),
        Outcome::Applied { sent_index: None }
    ));
    let retry_id = driver.hosts[&five.value].next_request_id;
    assert!(matches!(
        driver.step(five, Event::Stabilize).unwrap(),
        Outcome::Applied { sent_index: Some(_) }
    ));
    assert!(matches!(
        driver.step(five, Event::Timeout { request_id: retry_id }).unwrap(),
        Outcome::Applied { sent_index: Some(_) }
    ));
    assert_eq!(driver.hosts[&five.value].successors.map(|id| id.value), [7, 10, 11]);

    let history = driver.history.len();
    assert!(matches!(
        driver.step(zero, Event::Deliver { sent_index: reply }).unwrap(),
        Outcome::Discarded(DiscardReason::ObsoleteStabilizationReply)
    ));
    assert_eq!(driver.hosts[&zero.value].successors.map(|id| id.value), [5, 10, 20]);
    assert_eq!(driver.history.len(), history);
    assert_ring_invariant(&driver);

    // The original request still yields a fresh reply for the same request id.
    assert!(matches!(
        driver.step(five, Event::Deliver { sent_index: request }).unwrap(),
        Outcome::Applied { sent_index: Some(index) } if index == history
    ));
    assert!(matches!(
        driver.history[history].msg,
        Message::StabilizeFromSuccessorReply { request_id: id, succ_list, .. }
            if id == request_id && succ_list.map(|id| id.value) == [7, 10, 11]
    ));
    assert!(matches!(
        driver.step(zero, Event::Deliver { sent_index: history }).unwrap(),
        Outcome::Applied { sent_index: Some(_) }
    ));
    assert!(driver.hosts[&zero.value].pending_request.is_none());
    assert_eq!(driver.hosts[&zero.value].successors.map(|id| id.value), [5, 7, 10]);
    assert_ring_invariant(&driver);

    assert!(matches!(
        driver.step(zero, Event::Stabilize).unwrap(),
        Outcome::Applied { sent_index: Some(_) }
    ));
    assert_ring_invariant(&driver);
}

#[test]
fn obsolete_successor_reply_from_a_failed_sender_is_a_stutter() {
    let [zero, five, six, seven] = [0, 5, 6, 7].map(HostID::new);
    let mut driver = stale_origin_ring();
    let request_id = driver.hosts[&zero.value].next_request_id;
    let (request, reply) = delayed_reply(&mut driver, zero, five);

    // The reply is in flight while the entire tail of its snapshot fails.
    for id in [seven, six, five] {
        assert!(matches!(
            driver.step(id, Event::Fail).unwrap(),
            Outcome::Applied { sent_index: None }
        ));
    }
    let history = driver.history.len();
    assert!(matches!(
        driver.step(zero, Event::Deliver { sent_index: reply }).unwrap(),
        Outcome::Discarded(DiscardReason::ObsoleteStabilizationReply)
    ));
    assert_eq!(driver.hosts[&zero.value].successors.map(|id| id.value), [5, 10, 20]);
    assert_eq!(driver.history.len(), history);
    assert_ring_invariant(&driver);

    // A failed sender cannot answer the redelivered request.
    assert!(matches!(
        driver.step(five, Event::Deliver { sent_index: request }).unwrap(),
        Outcome::Ignored
    ));
    assert_eq!(driver.history.len(), history);

    // The timeout drops the dead head, asks 10, and the fresh reply completes it.
    assert!(matches!(
        driver.step(zero, Event::Timeout { request_id }).unwrap(),
        Outcome::Applied { sent_index: Some(index) } if index == history
    ));
    assert_eq!(driver.hosts[&zero.value].successors.map(|id| id.value), [10, 20, 21]);
    assert!(driver.hosts[&zero.value].pending_request.is_some());
    assert_ring_invariant(&driver);

    assert!(matches!(
        driver.step(HostID::new(10), Event::Deliver { sent_index: history }).unwrap(),
        Outcome::Applied { sent_index: Some(index) } if index == history + 1
    ));
    assert!(matches!(
        driver.step(zero, Event::Deliver { sent_index: history + 1 }).unwrap(),
        Outcome::Applied { sent_index: Some(_) }
    ));
    // 10's predecessor (7) is between 0 and 10, so 0 asks 7 next; 7 has
    // failed, and the timeout turns that into a rectify trigger.
    let follow_up = match driver.hosts[&zero.value].pending_request {
        Some((peer, Message::StabilizeFromPredecessorReq { request_id })) => {
            assert_eq!(peer.value, 7);
            request_id
        }
        _ => panic!("expected a predecessor follow-up after adopting 10"),
    };
    assert!(matches!(
        driver.step(zero, Event::Timeout { request_id: follow_up }).unwrap(),
        Outcome::Applied { sent_index: Some(_) }
    ));
    assert!(driver.hosts[&zero.value].pending_request.is_none());
    assert_ring_invariant(&driver);
    assert!(matches!(
        driver.step(zero, Event::Stabilize).unwrap(),
        Outcome::Applied { sent_index: Some(_) }
    ));
}
