use super::{Event, LocalDriver, Outcome};
use crate::{
    implementation::{CounterExhausted, DiscardReason, HostState, LookupStatus, Message},
    ring::HostID,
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
        Outcome::Applied {
            sent_index: Some(5)
        }
    ));
    assert_eq!(driver.history.len(), 6);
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
    assert!(matches!(
        driver.step(contact, Event::Fail).unwrap(),
        Outcome::Ignored
    ));
    assert!(matches!(
        driver.step(joining, Event::Register).unwrap(),
        Outcome::Applied { sent_index: None }
    ));
    assert!(matches!(
        driver.step(joining, Event::Register).unwrap(),
        Outcome::Ignored
    ));

    // An inactive registration has no valid successor list for a Fail step.
    assert!(matches!(
        driver.step(joining, Event::Fail).unwrap(),
        Outcome::Ignored
    ));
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
            HostState::new(
                HostID::new(owner),
                successors.map(HostID::new),
                HostID::new(0),
            ),
        );
    }
    let mut driver = LocalDriver::new(hosts);
    let removed = HostID::new(10);

    // Five principals would survive, but position zero would lose its only live successor.
    assert!(matches!(
        driver.step(removed, Event::Fail).unwrap(),
        Outcome::Ignored
    ));
    assert!(driver.hosts[&removed.value].is_live);
    assert!(driver.history.is_empty());
}

#[test]
fn driver_accepts_a_matching_reply_with_a_delayed_snapshot() {
    let [owner, successor] = [10, 20].map(HostID::new);
    let host = HostState::new(owner, [20, 40, 50].map(HostID::new), successor);
    let peer = HostState::new(successor, [30, 40, 50].map(HostID::new), owner);
    let mut driver = LocalDriver::new(HashMap::from([(10, host), (20, peer)]));

    assert!(matches!(
        driver.step(owner, Event::Stabilize).unwrap(),
        Outcome::Applied {
            sent_index: Some(0)
        }
    ));
    assert!(matches!(
        driver
            .step(successor, Event::Deliver { sent_index: 0 })
            .unwrap(),
        Outcome::Applied {
            sent_index: Some(1)
        }
    ));
    assert!(matches!(
        driver.step(successor, Event::Stabilize).unwrap(),
        Outcome::Applied {
            sent_index: Some(2)
        }
    ));
    assert!(matches!(
        driver
            .step(successor, Event::Timeout { request_id: 0 })
            .unwrap(),
        Outcome::Applied {
            sent_index: Some(3)
        }
    ));
    assert_eq!(
        driver.hosts[&20].successors.map(|id| id.value),
        [40, 50, 51]
    );

    assert!(matches!(
        driver
            .step(owner, Event::Deliver { sent_index: 1 })
            .unwrap(),
        Outcome::Applied {
            sent_index: Some(4)
        }
    ));
    assert_eq!(
        driver.hosts[&10].successors.map(|id| id.value),
        [20, 30, 40]
    );
}

fn stabilize_and_drain(driver: &mut LocalDriver, member: HostID) {
    let mut outcome = driver.step(member, Event::Stabilize).unwrap();
    assert!(matches!(
        outcome,
        Outcome::Applied {
            sent_index: Some(_)
        }
    ));
    for _ in 0..16 {
        let Outcome::Applied {
            sent_index: Some(sent_index),
        } = outcome
        else {
            assert!(matches!(outcome, Outcome::Applied { sent_index: None }));
            return;
        };
        let packet = driver.history[sent_index];
        outcome = if driver.hosts[&packet.dst.value].is_live {
            driver
                .step(packet.dst, Event::Deliver { sent_index })
                .unwrap()
        } else {
            let request_id = match packet.msg {
                Message::StabilizeFromSuccessorReq { request_id }
                | Message::StabilizeFromPredecessorReq { request_id }
                | Message::RectifyRequest { request_id, .. } => request_id,
                _ => panic!("expected a query to the departed peer"),
            };
            driver
                .step(packet.src, Event::Timeout { request_id })
                .unwrap()
        };
    }
    panic!("maintenance exceeded the test scheduler's 16-call budget");
}

fn assert_ideal_ring(driver: &LocalDriver, ordered_members: &[u64]) {
    assert_eq!(
        driver.hosts.values().filter(|host| host.is_live).count(),
        ordered_members.len()
    );
    for (i, id) in ordered_members.iter().enumerate() {
        let count = ordered_members.len();
        let host = &driver.hosts[id];
        assert!(host.is_live);
        assert_eq!(
            host.predecessor.value,
            ordered_members[(i + count - 1) % count]
        );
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
            Outcome::Applied {
                sent_index: Some(_)
            }
        ));
    }
    for _ in 0..10 {
        for member in members {
            assert!(matches!(
                driver.step(member, Event::Stabilize).unwrap(),
                Outcome::Ignored
            ));
            assert!(matches!(
                driver
                    .step(member, Event::Timeout { request_id: 0 })
                    .unwrap(),
                Outcome::Ignored
            ));
        }
    }
    assert_eq!(driver.history.len(), members.len());
    assert!(driver
        .hosts
        .values()
        .all(|host| host.pending_request.is_some()));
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
    ]
    .into_iter()
    .enumerate()
    {
        assert!(matches!(
            driver.step(id, event).unwrap(),
            Outcome::Applied { sent_index: Some(sent) } if sent == index
        ));
    }
    let old_notify = 2;
    assert!(matches!(
        driver.history[old_notify].msg,
        Message::RectifyTrigger { .. }
    ));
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
    for (id, sent_index) in [
        (recipient, old_notify),
        (contact, first),
        (recipient, first + 1),
    ] {
        assert!(matches!(
            driver.step(id, Event::Deliver { sent_index }).unwrap(),
            Outcome::Applied { .. }
        ));
    }
    assert_eq!(driver.hosts[&10].predecessor.value, departing.value);
    assert!(!driver.hosts[&departing.value].is_live);
}

#[test]
fn lookup_from_every_member_on_a_non_bootstrap_ring() {
    let modulus = 1u64 << crate::ring::M;
    let ids = [4, 11, 25, 84, modulus - 10];
    let mut hosts = HashMap::new();
    for (i, &value) in ids.iter().enumerate() {
        let successors = [1, 2, 3].map(|offset| HostID::new(ids[(i + offset) % ids.len()]));
        let predecessor = HostID::new(ids[(i + ids.len() - 1) % ids.len()]);
        hosts.insert(
            value,
            HostState::new(HostID::new(value), successors, predecessor),
        );
    }
    hosts.insert(14, HostState::inactive(HostID::new(14)));
    let driver = LocalDriver::new(hosts);

    for start in ids.map(HostID::new) {
        for (key, expected) in [
            (4, 4),                       // Exact hit.
            (84, 84),                     // Exact hit after multiple hops from some starts.
            (12, 25),                     // Strictly between adjacent members.
            (14, 25),                     // Inactive position.
            (0, 4),                       // Wraparound, low side.
            (modulus - 1, 4),             // Wraparound, high side.
            (modulus - 10, modulus - 10), // Exact hit near the top of the ring.
        ] {
            assert_eq!(
                driver.lookup(start, HostID::new(key)).map(|id| id.value),
                Some(expected),
            );
        }
    }

    for start in [14, 15].map(HostID::new) {
        assert!(driver.lookup(start, HostID::new(4)).is_none());
    }
}

#[test]
fn lookup_on_a_singleton_ring() {
    let member = HostID::new(10);
    let host = HostState::new(member, [member; crate::hosts::R], member);
    let mut driver = LocalDriver::new(HashMap::from([(member.value, host)]));

    for key in [0, 10, 20].map(HostID::new) {
        assert_eq!(
            driver.lookup(member, key).map(|id| id.value),
            Some(member.value)
        );
        let request = sent_index(driver.step(member, Event::Lookup { start: member, key }));
        let reply = sent_index(driver.step(
            member,
            Event::Deliver {
                sent_index: request,
            },
        ));
        assert!(matches!(
            driver.step(member, Event::Deliver { sent_index: reply }),
            Ok(Outcome::Applied { sent_index: None })
        ));
        assert!(matches!(
            driver.lookup_status(member), Some(LookupStatus::Found(owner)) if owner.value == member.value
        ));
    }
}

fn sent_index(result: Result<Outcome, CounterExhausted>) -> usize {
    match result.unwrap() {
        Outcome::Applied {
            sent_index: Some(index),
        } => index,
        other => panic!("expected a send, got {other:?}"),
    }
}

#[test]
fn host_lookup_follows_packets_and_discards_replayed_replies() {
    let mut driver = LocalDriver::bootstrap();
    let requester = HostID::new(0);
    let start = HostID::new(10);
    let key = HostID::new(5);
    sent_index(driver.step(requester, Event::Stabilize));
    let mut request = sent_index(driver.step(requester, Event::Lookup { start, key }));
    assert!(matches!(
        driver.step(requester, Event::Lookup { start, key }),
        Ok(Outcome::Ignored)
    ));

    for (round, peer) in [10, 20, 30, 0].into_iter().enumerate() {
        let query = driver.history[request];
        assert_eq!(query.dst.value, peer);
        assert!(
            matches!(query.msg, Message::LookupRequest { request_id } if request_id == round as u64)
        );
        let reply = sent_index(driver.step(
            query.dst,
            Event::Deliver {
                sent_index: request,
            },
        ));
        let obsolete_reply = sent_index(driver.step(
            query.dst,
            Event::Deliver {
                sent_index: request,
            },
        ));
        let received = driver.step(requester, Event::Deliver { sent_index: reply });
        if round < 3 {
            request = sent_index(received);
        } else {
            assert!(matches!(
                received,
                Ok(Outcome::Applied { sent_index: None })
            ));
        }
        assert!(matches!(
            driver.step(
                requester,
                Event::Deliver {
                    sent_index: obsolete_reply
                }
            ),
            Ok(Outcome::Discarded(DiscardReason::StaleReply))
        ));
    }
    let host = &driver.hosts[&requester.value];
    assert!(matches!(
        driver.lookup_status(requester), Some(LookupStatus::Found(owner)) if owner.value == 10
    ));
    assert!(matches!(
        host.pending_request,
        Some((_, Message::StabilizeFromSuccessorReq { request_id: 0 }))
    ));
    assert_eq!(host.next_request_id, 1);
    assert_eq!(host.next_lookup_id, 4);
}

#[test]
fn host_lookup_timeout_ignores_old_timers_and_replies() {
    let mut driver = LocalDriver::bootstrap();
    let [requester, start, key] = [0, 30, 0].map(HostID::new);
    let request = sent_index(driver.step(requester, Event::Lookup { start, key }));
    let reply = sent_index(driver.step(
        start,
        Event::Deliver {
            sent_index: request,
        },
    ));
    assert!(matches!(
        driver.step(requester, Event::LookupTimeout { request_id: 0 }),
        Ok(Outcome::Applied { sent_index: None })
    ));
    assert!(matches!(
        driver.lookup_status(requester),
        Some(LookupStatus::Incomplete)
    ));

    let fresh = sent_index(driver.step(requester, Event::Lookup { start, key }));
    assert!(matches!(
        driver.step(requester, Event::LookupTimeout { request_id: 0 }),
        Ok(Outcome::Ignored)
    ));
    assert!(matches!(
        driver.step(requester, Event::Deliver { sent_index: reply }),
        Ok(Outcome::Discarded(DiscardReason::StaleReply))
    ));
    let fresh_reply = sent_index(driver.step(start, Event::Deliver { sent_index: fresh }));
    assert!(matches!(
        driver.step(
            requester,
            Event::Deliver {
                sent_index: fresh_reply
            }
        ),
        Ok(Outcome::Applied { sent_index: None })
    ));
    assert!(matches!(
        driver.lookup_status(requester), Some(LookupStatus::Found(owner)) if owner.value == 0
    ));
}

#[test]
fn host_lookup_stops_at_the_hop_budget() {
    let [member, successor, key] = [10, 20, 30].map(HostID::new);
    let host = HostState::new(member, [successor; crate::hosts::R], successor);
    let mut driver = LocalDriver::new(HashMap::from([(member.value, host)]));

    let request = sent_index(driver.step(member, Event::Lookup { start: member, key }));
    let reply = sent_index(driver.step(
        member,
        Event::Deliver {
            sent_index: request,
        },
    ));
    assert!(matches!(
        driver.step(member, Event::Deliver { sent_index: reply }),
        Ok(Outcome::Applied { sent_index: None })
    ));
    assert!(matches!(
        driver.lookup_status(member),
        Some(LookupStatus::Incomplete)
    ));
    assert_eq!(driver.history.len(), 2);
}
