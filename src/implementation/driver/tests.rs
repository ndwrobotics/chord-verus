use super::{Driver, Event, Outcome};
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
fn driver_checks_host_and_system_failure_guards() {
    let mut driver = Driver::bootstrap();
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
    let mut driver = Driver::new(hosts);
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
    let mut driver = Driver::new(HashMap::from([(10, host), (20, peer)]));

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
    hosts.insert(modulus + 4, HostState::inactive(HostID::new(4)));
    let driver = Driver::new(hosts);
    let router = driver.snapshot_router();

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
            let key = HostID::new(key);
            let successor_owner = driver.lookup(start, key).map(|id| id.value);
            assert_eq!(successor_owner, Some(expected));
            assert_eq!(router.lookup(start, key).map(|id| id.value), successor_owner);
        }
    }

    for start in [14, 15].map(HostID::new) {
        let key = HostID::new(4);
        assert!(driver.lookup(start, key).is_none());
        assert!(router.lookup(start, key).is_none());
    }
}

#[test]
fn driver_meets_logical_deadlines_through_repair_and_rejoin() {
    const MAX_DELAY: usize = 2;
    const BOOTSTRAP_PERIOD: usize = 28;
    const STABILIZATION_PERIOD: usize = 48;
    const BOOTSTRAP_ROUNDS: usize = 3;

    fn apply(driver: &mut Driver, actor: HostID, event: Event) -> Option<usize> {
        match driver.step(actor, event).unwrap() {
            Outcome::Applied { sent_index } => sent_index,
            outcome => panic!("unexpected outcome for node {}: {outcome:?}", actor.value),
        }
    }

    let original = [0, 10, 20, 30].map(HostID::new);
    let expanded = [0, 5, 10, 20, 30].map(HostID::new);
    let joining = expanded[1];
    let mut driver = Driver::new(
        original
            .iter()
            .enumerate()
            .map(|(i, &owner)| {
                let successors = [1, 2, 3].map(|offset| original[(i + offset) % original.len()]);
                // The valid bootstrap lists leave node 10's predecessor to be repaired.
                let predecessor = if i == 1 { owner } else { original[(i + 3) % 4] };
                (owner.value, HostState::new(owner, successors, predecessor))
            })
            .collect(),
    );
    assert_eq!(driver.hosts[&10].predecessor.value, 10);

    let mut tick = 0;
    let mut starts = Vec::new();
    let mut dispatched = 0;
    let mut longest_delay = 0;
    let bootstrap_end = BOOTSTRAP_ROUNDS * BOOTSTRAP_PERIOD;
    let mut rejoined_at = 0;

    // Repeat serial stabilization turns. Each send is dispatched by its real
    // history index, with an intervening stutter for stabilization replies.
    for round in 0..8 {
        if round == BOOTSTRAP_ROUNDS {
            assert_eq!(tick, bootstrap_end);
            let contact = original[0];
            for (event, live) in [
                (Event::Register, false),
                (Event::Join { contact }, true),
                (Event::Fail, false),
                (Event::Join { contact }, true),
            ] {
                assert_eq!(apply(&mut driver, joining, event), None);
                assert_eq!(driver.hosts[&joining.value].is_live, live);
                tick += 1;
            }
            rejoined_at = tick;
        }
        let members: &[HostID] = if round < BOOTSTRAP_ROUNDS {
            &original
        } else {
            &expanded
        };
        for &owner in members {
            let start = tick;
            let first = apply(&mut driver, owner, Event::Stabilize)
                .expect("stabilization must send a query");
            starts.push((owner.value, tick));
            let mut sent = Some(first);
            let mut sent_at = tick;
            tick += 1;

            while let Some(index) = sent {
                assert_eq!(index, dispatched);
                assert!(
                    tick - start < STABILIZATION_PERIOD,
                    "stabilization turn exceeded the period"
                );
                let packet = &driver.history[index];
                let recipient = packet.dst;
                if matches!(
                    packet.msg,
                    Message::StabilizeFromSuccessorReply { .. }
                        | Message::StabilizeFromPredecessorReply { .. }
                ) {
                    let event = Event::Deliver {
                        sent_index: usize::MAX,
                    };
                    assert!(matches!(
                        driver.step(owner, event).unwrap(),
                        Outcome::Ignored
                    ));
                    tick += 1;
                }
                sent = apply(&mut driver, recipient, Event::Deliver { sent_index: index });
                let delay = tick - sent_at;
                assert!(
                    (1..=MAX_DELAY).contains(&delay),
                    "dispatch {index} took {delay} ticks"
                );
                longest_delay = longest_delay.max(delay);
                dispatched += 1;
                sent_at = tick;
                tick += 1;
            }
            assert_eq!(dispatched, driver.history.len());
        }

        // The initial predecessor repair fits in one round. Allow successor
        // lists to propagate after rejoin, then check continued maintenance.
        if round < BOOTSTRAP_ROUNDS || round >= BOOTSTRAP_ROUNDS + 2 {
            let n = members.len();
            for (i, owner) in members.iter().enumerate() {
                let host = &driver.hosts[&owner.value];
                assert!(host.is_live && host.pending_request.is_none());
                assert_eq!(
                    host.predecessor.value,
                    members[(i + n - 1) % n].value,
                    "round {round}"
                );
                assert_eq!(
                    host.successors.map(|id| id.value),
                    [1, 2, 3].map(|offset| members[(i + offset) % n].value),
                    "round {round}"
                );
            }
        }
    }
    assert_eq!(longest_delay, MAX_DELAY);

    // Check every full window in the observed prefix, including windows
    // crossing the membership changes for hosts that stayed live.
    for (period, end, members) in [
        (BOOTSTRAP_PERIOD, bootstrap_end, original.as_slice()),
        (STABILIZATION_PERIOD, tick, expanded.as_slice()),
    ] {
        for start in 0..=end - period {
            for owner in members {
                // Before rejoin, node 5 was live for only one pre-state.
                if owner.value == joining.value && start < rejoined_at {
                    continue;
                }
                assert!(starts.iter().any(|&(id, at)| id == owner.value && (start..start + period).contains(&at)),
                    "node {} missed stabilization in the {period}-tick window at {start}", owner.value);
            }
        }
    }
}

#[test]
fn delayed_stabilization_replies_cannot_strand_a_live_member() {
    fn apply(driver: &mut Driver, actor: u64, event: Event) -> Option<usize> {
        match driver.step(HostID::new(actor), event).unwrap() {
            Outcome::Applied { sent_index } => sent_index,
            other => panic!("node {actor}: {other:?}"),
        }
    }

    fn deliver(driver: &mut Driver, index: usize) -> Option<usize> {
        let recipient = driver.history[index].dst.value;
        apply(driver, recipient, Event::Deliver { sent_index: index })
    }

    fn stabilize(driver: &mut Driver, actor: u64) {
        let mut pending = apply(driver, actor, Event::Stabilize);
        while let Some(index) = pending {
            pending = deliver(driver, index);
        }
    }

    for learn_first_successor_early in [true, false] {
        let mut driver = Driver::bootstrap();
        let owner = HostID::new(0);
        let mut candidate_query = None;
        for (joining, contact) in [(5, 0), (6, 5), (7, 6)] {
            apply(&mut driver, joining, Event::Register);
            apply(&mut driver, joining, Event::Join { contact: HostID::new(contact) });
            stabilize(&mut driver, joining);
            if contact != 0 || learn_first_successor_early {
                stabilize(&mut driver, contact);
            } else {
                // Query node 10 while 5 is still its predecessor, then delay the query to 5.
                let query = apply(&mut driver, owner.value, Event::Stabilize).unwrap();
                let reply = deliver(&mut driver, query).unwrap();
                candidate_query = deliver(&mut driver, reply);
                assert!(candidate_query.is_some());
            }
        }
        stabilize(&mut driver, 5);
        assert_eq!(driver.hosts[&5].successors.map(|id| id.value), [6, 7, 10]);

        let query = candidate_query.unwrap_or_else(|| {
            apply(&mut driver, owner.value, Event::Stabilize).unwrap()
        });
        let request = driver.history[query];
        assert_eq!(request.dst.value, 5);
        let request_id = match request.msg {
            Message::StabilizeFromSuccessorReq { request_id } if learn_first_successor_early => request_id,
            Message::StabilizeFromPredecessorReq { request_id } if !learn_first_successor_early => request_id,
            _ => panic!("unexpected stabilization query"),
        };
        let reply = deliver(&mut driver, query).unwrap();
        for failed in [5, 6, 7] {
            apply(&mut driver, failed, Event::Fail);
        }
        let before = driver.hosts[&owner.value].successors.map(|id| id.value);
        let history_len = driver.history.len();
        assert!(matches!(
            driver.step(owner, Event::Deliver { sent_index: reply }).unwrap(),
            Outcome::Ignored
        ));
        assert_eq!(driver.hosts[&owner.value].successors.map(|id| id.value), before);
        assert_eq!(driver.history.len(), history_len);
        assert_eq!(driver.hosts[&owner.value].pending_request.unwrap().0.value, 5);

        // The timeout falls back to node 10 in either path.
        let sent = apply(&mut driver, owner.value, Event::Timeout { request_id }).unwrap();
        assert_eq!(driver.hosts[&owner.value].successors[0].value, 10);
        assert_eq!(driver.history[sent].dst.value, 10);
        let pending_peer = driver.hosts[&owner.value].pending_request.map(|(peer, _)| peer.value);
        assert_eq!(pending_peer, learn_first_successor_early.then_some(10));
    }
}
