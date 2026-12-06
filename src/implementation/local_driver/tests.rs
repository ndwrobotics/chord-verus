use super::{Event, LocalDriver, Outcome};
use crate::{
    implementation::{CounterExhausted, DiscardReason, HostState, Message},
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
fn driver_accepts_a_matching_reply_with_a_delayed_snapshot() {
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

    assert!(matches!(
        driver.step(owner, Event::Deliver { sent_index: 1 }).unwrap(),
        Outcome::Applied { sent_index: Some(4) }
    ));
    assert_eq!(driver.hosts[&10].successors.map(|id| id.value), [20, 30, 40]);
}
