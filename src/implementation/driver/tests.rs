use super::{Driver, Event, Outcome};
use crate::{
    implementation::{CounterExhausted, DiscardReason, HostState, Message},
    ring::HostID,
};
use std::collections::HashMap;

#[test]
fn failure_rejects_leaving_a_survivor_without_a_live_successor() {
    let hosts = [
        (0, [1, 2, 10], 40),
        (10, [20, 30, 40], 0),
        (20, [30, 40, 0], 10),
        (30, [40, 0, 10], 20),
        (40, [0, 10, 20], 30),
    ]
    .into_iter()
    .map(|(id, successors, predecessor)| {
        (
            id,
            HostState::new(HostID::new(id), successors.map(HostID::new), HostID::new(predecessor)),
        )
    })
    .collect();
    let mut driver = Driver::new(hosts);
    // Four principals would remain, but node 0 would have no live successor.
    assert!(!driver.fail(HostID::new(10)));
    assert!(driver.host(HostID::new(10)).unwrap().is_live);
    assert!(driver.history.is_empty());
}

#[test]
fn round_counter_preflight_checks_the_exact_budget_boundary() {
    let hosts = (0..4).map(|id| {
        let successors = [1, 2, 3].map(|offset| HostID::new((id + offset) % 4));
        (id, HostState::new(HostID::new(id), successors, HostID::new((id + 3) % 4)))
    }).collect();
    let mut driver = Driver::new(hosts);
    let keys = driver.registered_keys();
    let limit = u64::MAX - (keys.len() * super::serial::TURN_BUDGET) as u64;
    driver.hosts.get_mut(&0).unwrap().next_request_id = limit;
    assert!(driver.can_complete_round(&keys));
    driver.hosts.get_mut(&0).unwrap().next_request_id = limit + 1;
    assert!(!driver.can_complete_round(&keys));
}

#[test]
fn driver_delivers_only_packets_in_history() {
    let owner = HostID::new(10);
    let successor = HostID::new(20);
    let host = HostState::new(owner, [20, 30, 35].map(HostID::new), HostID::new(5));
    let peer = HostState::new(successor, [30, 40, 10].map(HostID::new), owner);
    let mut driver = Driver::new(HashMap::from([(10, host), (20, peer)]));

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
    let mut driver = Driver::new(HashMap::from([(10, notifying_host), (20, host), (5, peer)]));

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
    let mut driver = Driver::new(HashMap::from([(10, host)]));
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
fn driver_rolls_back_a_successor_refresh_when_notification_ids_are_exhausted() {
    let [owner, successor] = [10, 20].map(HostID::new);
    let host = HostState {
        next_request_id: u64::MAX - 1,
        ..HostState::new(owner, [20, 30, 35].map(HostID::new), HostID::new(5))
    };
    let peer = HostState::new(successor, [30, 40, 10].map(HostID::new), owner);
    let mut driver = Driver::new(HashMap::from([(10, host), (20, peer)]));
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
        driver.step(owner, Event::Deliver { sent_index: 1 }),
        Err(CounterExhausted)
    ));
    let waiting = &driver.hosts[&10];
    assert_eq!(waiting.successors.map(|id| id.value), [20, 30, 35]);
    assert_eq!(waiting.next_request_id, u64::MAX);
    assert!(matches!(
        waiting.pending_request,
        Some((peer, Message::StabilizeFromSuccessorReq { request_id }))
            if peer.value == 20 && request_id == u64::MAX - 1
    ));
    assert_eq!(driver.history.len(), 2);
}
