use super::{CounterExhausted, HostState, Message, Packet};
use crate::ring::HostID;
use std::collections::HashMap;

#[test]
fn successor_reply_requires_the_pending_id() {
    let owner = HostID::new(10);
    let successor = HostID::new(20);
    let host = HostState::new(owner, [20, 30, 35].map(HostID::new), HostID::new(5));
    let peer = HostState::new(successor, [30, 40, 10].map(HostID::new), owner);
    let (waiting, request) = host.stabilize_from_successor_req().unwrap().unwrap();
    let (_, reply) = peer.receive(request.unwrap()).unwrap().unwrap();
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
    assert!(waiting.receive(stale).unwrap().is_none());

    let (updated, notification) = waiting.receive(reply).unwrap().unwrap();
    assert_eq!(updated.successors.map(|id| id.value), [20, 30, 40]);
    assert!(updated.pending_request.is_none());
    assert_eq!(updated.next_request_id, 1);
    let notification = notification.unwrap();
    assert_eq!(notification.dst.value, successor.value);
    assert!(matches!(notification.msg, Message::RectifyTrigger));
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
    let result = waiting.receive(Packet {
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
    let hosts = HashMap::from([(20, peer)]);
    assert!(waiting.handle_timeout(&hosts, 0).unwrap().is_none());

    let hosts = HashMap::from([(
        20,
        HostState {
            is_live: false,
            ..peer
        },
    )]);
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
    let (waiting, request) = host
        .receive(Packet {
            src: candidate,
            dst: owner,
            msg: Message::RectifyTrigger,
        })
        .unwrap()
        .unwrap();
    let (_, reply) = peer.receive(request.unwrap()).unwrap().unwrap();
    let (next, sent) = waiting.receive(reply.unwrap()).unwrap().unwrap();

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
    let (waiting, request) = host.stabilize_from_successor_req().unwrap().unwrap();
    let (_, reply) = peer.receive(request.unwrap()).unwrap().unwrap();
    let (waiting_for_closer, query) = waiting.receive(reply.unwrap()).unwrap().unwrap();
    let query = query.unwrap();
    assert_eq!(query.dst.value, candidate.value);
    assert!(matches!(
        query.msg,
        Message::StabilizeFromPredecessorReq { request_id: 1 }
    ));

    let (_, reply) = closer.receive(query).unwrap().unwrap();
    let (updated, notification) = waiting_for_closer.receive(reply.unwrap()).unwrap().unwrap();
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

    for (candidate, expected_predecessor) in [(0, 0), (5, last), (last, last), (10, last)] {
        let (waiting, request) = host
            .receive(Packet {
                src: HostID::new(candidate),
                dst: owner,
                msg: Message::RectifyTrigger,
            })
            .unwrap()
            .unwrap();
        let (_, reply) = peer.receive(request.unwrap()).unwrap().unwrap();
        let reply = reply.unwrap();
        let wrong_candidate = Packet {
            msg: Message::RectifyResponse {
                request_id: 0,
                candidate: HostID::new(1),
            },
            ..reply
        };
        assert!(waiting.receive(wrong_candidate).unwrap().is_none());

        let (updated, sent) = waiting.receive(reply).unwrap().unwrap();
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
    let hosts = HashMap::from([(last, contact), (10, peer)]);
    let (waiting, request) = host.stabilize_from_successor_req().unwrap().unwrap();
    let (_, old_reply) = peer.receive(request.unwrap()).unwrap().unwrap();
    let old_reply = old_reply.unwrap();

    assert!(waiting.fail(&HashMap::from([(last, contact)])).is_none());
    let failed = waiting.fail(&hosts).unwrap();
    assert!(!failed.is_live);
    assert!(failed.pending_request.is_none());
    assert!(failed.receive(old_reply).unwrap().is_none());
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
    assert!(waiting.receive(old_reply).unwrap().is_none());
    let (_, fresh_reply) = peer.receive(request).unwrap().unwrap();
    let (updated, _) = waiting.receive(fresh_reply.unwrap()).unwrap().unwrap();
    assert!(updated.pending_request.is_none());
}

#[test]
fn rectify_timeout_can_replace_a_dead_predecessor_outside_the_arc() {
    let [owner, predecessor, candidate] = [20, 10, 5].map(HostID::new);
    let host = HostState::new(owner, [30, 40, 50].map(HostID::new), predecessor);
    let (waiting, _) = host
        .receive(Packet {
            src: candidate,
            dst: owner,
            msg: Message::RectifyTrigger,
        })
        .unwrap()
        .unwrap();

    let (next, sent) = waiting.handle_timeout(&HashMap::new(), 0).unwrap().unwrap();
    assert_eq!(next.predecessor.value, candidate.value);
    assert!(next.pending_request.is_none());
    assert!(sent.is_none());
}
