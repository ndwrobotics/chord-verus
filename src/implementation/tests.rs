use super::{CounterExhausted, Delivery, DiscardReason, HostState, Message, Packet};
use crate::ring::HostID;
use std::collections::HashMap;

impl Delivery {
    fn expect_handled(self) -> (HostState, Option<Packet>) {
        match self {
            Self::Handled(host, sent) => (host, sent),
            _ => panic!("expected handled packet"),
        }
    }
}

#[test]
fn driver_accepts_a_caller_selected_ring() {
    use super::driver::{Driver, Event, Outcome};

    let [a, b, c, d] = [5, 15, 25, 0x7fff_ffff_ffff_ffff].map(HostID::new);
    let hosts = HashMap::from([
        (a.value, HostState::new(a, [b, c, d], d)),
        (b.value, HostState::new(b, [c, d, a], a)),
        (c.value, HostState::new(c, [d, a, b], b)),
        (d.value, HostState::new(d, [a, b, c], c)),
    ]);
    let mut driver = Driver::new(hosts);
    assert!(matches!(
        driver.step(d, Event::Stabilize).unwrap(),
        Outcome::Applied { sent_index: Some(0) }
    ));
}

#[test]
fn successor_reply_requires_the_pending_id() {
    let owner = HostID::new(10);
    let successor = HostID::new(20);
    let host = HostState::new(owner, [20, 30, 35].map(HostID::new), HostID::new(5));
    let peer = HostState::new(successor, [30, 40, 10].map(HostID::new), owner);
    let hosts = HashMap::from([(successor.value, peer.copy_state())]);
    let (waiting, request) = host.stabilize_from_successor_req().unwrap().unwrap();
    let (_, reply) = peer.receive(&hosts, request.unwrap()).unwrap().expect_handled();
    let reply = reply.unwrap();
    let Message::StabilizeFromSuccessorReply {
        request_id,
        succ_list,
        prdc,
    } = reply.msg
    else {
        panic!("expected a successor reply");
    };

    let stale = Packet {
        msg: Message::StabilizeFromSuccessorReply {
            request_id: request_id + 1,
            succ_list,
            prdc,
        },
        ..reply
    };
    assert!(matches!(
        waiting.receive(&hosts, stale).unwrap(),
        Delivery::Discarded(DiscardReason::StaleReply)
    ));

    let (updated, notification) = waiting.receive(&hosts, reply).unwrap().expect_handled();
    assert_eq!(updated.successors.map(|id| id.value), [20, 30, 40]);
    assert!(updated.pending_request.is_none());
    assert_eq!(updated.next_request_id, 2);
    let notification = notification.unwrap();
    assert_eq!(notification.dst.value, successor.value);
    assert!(matches!(
        notification.msg,
        Message::RectifyTrigger { trigger_id: 1 }
    ));
}

#[test]
fn closer_candidate_requires_a_fresh_id() {
    let owner = HostID::new(30);
    let successor = HostID::new(10);
    let candidate = HostID::new(5);
    let host = HostState {
        next_request_id: u64::MAX - 1,
        ..HostState::new(owner, [10, 15, 20].map(HostID::new), HostID::new(25))
    };
    let (waiting, _) = host.stabilize_from_successor_req().unwrap().unwrap();
    let peer = HostState::new(successor, [15, 20, 25].map(HostID::new), candidate);
    let hosts = HashMap::from([(successor.value, peer)]);
    let result = waiting.receive(&hosts, Packet {
        src: successor,
        dst: owner,
        msg: Message::StabilizeFromSuccessorReply {
            request_id: u64::MAX - 1,
            succ_list: [15, 20, 25].map(HostID::new),
            prdc: candidate,
        },
    });

    assert!(matches!(result, Err(CounterExhausted)));
    assert_eq!(waiting.successors.map(|id| id.value), [10, 15, 20]);
    assert_eq!(waiting.next_request_id, u64::MAX);
    assert!(waiting.pending_request.is_some());
}

#[test]
fn successor_timeout_requires_the_current_request_and_a_dead_peer() {
    let owner = HostID::new(10);
    let tail = (1u64 << crate::ring::M) - 1;
    let host = HostState::new(owner, [20, 30, tail].map(HostID::new), HostID::new(5));
    let (waiting, _) = host.stabilize_from_successor_req().unwrap().unwrap();
    let peer = HostState::new(HostID::new(20), [30, tail, 10].map(HostID::new), owner);
    let mut hosts = HashMap::from([(20, peer)]);
    assert!(waiting.handle_timeout(&hosts, 0).unwrap().is_none());

    hosts.get_mut(&20).unwrap().is_live = false;
    assert!(waiting.handle_timeout(&hosts, 1).unwrap().is_none());
    let (next, request) = waiting.handle_timeout(&hosts, 0).unwrap().unwrap();
    assert_eq!(next.successors.map(|id| id.value), [30, tail, 0]);
    let request = request.unwrap();
    assert_eq!(request.dst.value, 30);
    assert!(matches!(
        request.msg,
        Message::StabilizeFromSuccessorReq { request_id: 1 }
    ));
}

#[test]
fn rectify_response_can_update_without_sending_a_packet() {
    let owner = HostID::new(20);
    let predecessor = HostID::new(5);
    let candidate = HostID::new(10);
    let host = HostState::new(owner, [30, 40, 50].map(HostID::new), predecessor);
    let peer = HostState::new(predecessor, [10, 20, 30].map(HostID::new), HostID::new(50));
    let hosts = HashMap::from([(predecessor.value, peer.copy_state())]);
    let (waiting, request) = host
        .receive(&hosts, Packet {
            src: candidate,
            dst: owner,
            msg: Message::RectifyTrigger { trigger_id: 0 },
        })
        .unwrap()
        .expect_handled();
    let (_, reply) = peer.receive(&hosts, request.unwrap()).unwrap().expect_handled();
    let (next, sent) = waiting.receive(&hosts, reply.unwrap()).unwrap().expect_handled();

    assert_eq!(next.predecessor.value, candidate.value);
    assert!(next.pending_request.is_none());
    assert!(sent.is_none());
}

#[test]
fn closer_stabilization_reply_and_timeout_choose_different_successors() {
    let last = (1u64 << crate::ring::M) - 1;
    let [owner, candidate, successor] = [last, 0, 30].map(HostID::new);
    let host = HostState::new(owner, [30, 35, 45].map(HostID::new), HostID::new(50));
    let peer = HostState::new(successor, [40, 50, 60].map(HostID::new), candidate);
    let closer = HostState::new(candidate, [30, 40, 50].map(HostID::new), owner);
    let hosts = HashMap::from([
        (successor.value, peer.copy_state()),
        (candidate.value, closer.copy_state()),
    ]);
    let (waiting, request) = host.stabilize_from_successor_req().unwrap().unwrap();
    let (_, reply) = peer.receive(&hosts, request.unwrap()).unwrap().expect_handled();
    let (waiting_for_closer, query) = waiting.receive(&hosts, reply.unwrap()).unwrap().expect_handled();
    let query = query.unwrap();
    assert_eq!(query.dst.value, candidate.value);
    assert!(matches!(
        query.msg,
        Message::StabilizeFromPredecessorReq { request_id: 1 }
    ));

    let (_, reply) = closer.receive(&hosts, query).unwrap().expect_handled();
    let (updated, notification) = waiting_for_closer
        .receive(&hosts, reply.unwrap())
        .unwrap()
        .expect_handled();
    assert_eq!(updated.successors.map(|id| id.value), [0, 30, 40]);
    assert_eq!(notification.unwrap().dst.value, candidate.value);

    let (fallback, notification) = waiting_for_closer
        .handle_timeout(&HashMap::new(), 1)
        .unwrap()
        .unwrap();
    assert_eq!(fallback.successors.map(|id| id.value), [30, 40, 50]);
    assert!(fallback.pending_request.is_none());
    assert_eq!(notification.unwrap().dst.value, successor.value);
}

#[test]
fn rectify_requires_the_pending_candidate_and_excludes_arc_endpoints() {
    let last = (1u64 << crate::ring::M) - 1;
    let [owner, predecessor] = [5, last].map(HostID::new);
    let host = HostState::new(owner, [10, 20, 30].map(HostID::new), predecessor);
    let peer = HostState::new(predecessor, [5, 10, 20].map(HostID::new), HostID::new(30));

    let hosts = HashMap::from([(predecessor.value, peer.copy_state())]);
    for (candidate, expected_predecessor) in [(0, 0), (5, last), (last, last), (10, last)] {
        let (waiting, request) = host
            .receive(&hosts, Packet {
                src: HostID::new(candidate),
                dst: owner,
                msg: Message::RectifyTrigger { trigger_id: 0 },
            })
            .unwrap()
            .expect_handled();
        let (_, reply) = peer.receive(&hosts, request.unwrap()).unwrap().expect_handled();
        let reply = reply.unwrap();
        let wrong_candidate = Packet {
            msg: Message::RectifyResponse {
                request_id: 0,
                candidate: HostID::new(1),
            },
            ..reply
        };
        assert!(matches!(
            waiting.receive(&hosts, wrong_candidate).unwrap(),
            Delivery::Discarded(DiscardReason::StaleReply)
        ));

        let (updated, sent) = waiting.receive(&hosts, reply).unwrap().expect_handled();
        assert_eq!(
            updated.predecessor.value, expected_predecessor,
            "candidate {candidate}"
        );
        assert!(updated.pending_request.is_none());
        assert!(sent.is_none());
    }
}

#[test]
fn rejoin_keeps_request_ids_and_rejects_a_reply_from_before_failure() {
    let last = (1u64 << crate::ring::M) - 1;
    let [owner, contact_id, successor] = [0, last, 10].map(HostID::new);
    let host = HostState::new(owner, [10, 20, 25].map(HostID::new), HostID::new(30));
    let contact = HostState::new(contact_id, [10, 20, 30].map(HostID::new), HostID::new(30));
    let peer = HostState::new(successor, [20, 30, last].map(HostID::new), owner);
    let contact_only = HashMap::from([(last, contact.copy_state())]);
    let hosts = HashMap::from([(last, contact), (10, peer)]);
    let peer = &hosts[&10];
    let (waiting, request) = host.stabilize_from_successor_req().unwrap().unwrap();
    let (_, old_reply) = peer.receive(&hosts, request.unwrap()).unwrap().expect_handled();
    let old_reply = old_reply.unwrap();

    assert!(waiting.fail(&contact_only).is_none());
    let failed = waiting.fail(&hosts).unwrap();
    assert!(!failed.is_live);
    assert!(failed.pending_request.is_none());
    assert!(matches!(
        failed.receive(&hosts, old_reply).unwrap(),
        Delivery::Ignored
    ));
    assert!(failed.join(&hosts, successor).is_none());

    let rejoined = failed.join(&hosts, contact_id).unwrap();
    assert!(rejoined.is_live);
    assert_eq!(rejoined.predecessor.value, last);
    assert_eq!(rejoined.successors.map(|id| id.value), [10, 20, 30]);
    let (waiting, request) = rejoined.stabilize_from_successor_req().unwrap().unwrap();
    let request = request.unwrap();
    assert!(matches!(
        request.msg,
        Message::StabilizeFromSuccessorReq { request_id: 1 }
    ));
    assert!(matches!(
        waiting.receive(&hosts, old_reply).unwrap(),
        Delivery::Discarded(DiscardReason::StaleReply)
    ));
    let (_, fresh_reply) = peer.receive(&hosts, request).unwrap().expect_handled();
    let (updated, _) = waiting
        .receive(&hosts, fresh_reply.unwrap())
        .unwrap()
        .expect_handled();
    assert!(updated.pending_request.is_none());
}

#[test]
fn rectify_timeout_can_replace_a_dead_predecessor_outside_the_arc() {
    let [owner, predecessor, candidate] = [20, 10, 5].map(HostID::new);
    let host = HostState::new(owner, [30, 40, 50].map(HostID::new), predecessor);
    let hosts = HashMap::new();
    let (waiting, _) = host
        .receive(&hosts, Packet {
            src: candidate,
            dst: owner,
            msg: Message::RectifyTrigger { trigger_id: 0 },
        })
        .unwrap()
        .expect_handled();

    let (next, sent) = waiting.handle_timeout(&HashMap::new(), 0).unwrap().unwrap();
    assert_eq!(next.predecessor.value, candidate.value);
    assert!(next.pending_request.is_none());
    assert!(sent.is_none());
}

#[test]
fn rectify_triggers_survive_rejoin_and_allow_out_of_order_delivery() {
    let [sender, owner, successor] = [5, 10, 20].map(HostID::new);
    let host = HostState::new(owner, [20, 30, 40].map(HostID::new), sender);
    let contact = HostState::new(sender, [20, 30, 40].map(HostID::new), successor);
    let peer = HostState::new(successor, [30, 40, 5].map(HostID::new), owner);
    let hosts = HashMap::from([(5, contact), (20, peer)]);
    let trigger = |trigger_id| Packet {
        src: sender,
        dst: owner,
        msg: Message::RectifyTrigger { trigger_id },
    };

    let (busy, _) = host.receive(&hosts, trigger(9)).unwrap().expect_handled();
    assert!(matches!(
        busy.receive(&hosts, trigger(9)).unwrap(),
        Delivery::Discarded(DiscardReason::DuplicateRectifyTrigger)
    ));
    assert!(matches!(
        busy.receive(&hosts, trigger(7)).unwrap(),
        Delivery::Ignored
    ));

    let failed = busy.fail(&hosts).unwrap();
    let rejoined = failed.join(&hosts, sender).unwrap();
    assert!(matches!(
        rejoined.receive(&hosts, trigger(9)).unwrap(),
        Delivery::Discarded(DiscardReason::DuplicateRectifyTrigger)
    ));
    let (waiting, query) = rejoined.receive(&hosts, trigger(7)).unwrap().expect_handled();
    assert!(matches!(
        query.unwrap().msg,
        Message::RectifyRequest { request_id: 1, .. }
    ));
    assert!(matches!(
        waiting.receive(&hosts, trigger(7)).unwrap(),
        Delivery::Discarded(DiscardReason::DuplicateRectifyTrigger)
    ));
}
