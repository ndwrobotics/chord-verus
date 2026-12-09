use super::*;
use crate::ring::{HostID, M};
use crate::{event_loop, initialize};
use std::{
    io::{ErrorKind, Write},
    net::{TcpListener, TcpStream},
    thread,
    time::{Duration, Instant},
};

fn reservations() -> (
    [(u64, SocketAddr); BOOTSTRAP_NODES],
    [TcpListener; BOOTSTRAP_NODES],
) {
    let listeners = std::array::from_fn(|_| TcpListener::bind("127.0.0.1:0").unwrap());
    let ids = [30, 0, 20, 10];
    let addresses =
        std::array::from_fn(|index| (ids[index], listeners[index].local_addr().unwrap()));
    (addresses, listeners)
}

#[test]
fn exchanges_stabilization_and_rectification_over_tcp() {
    let (addresses, [first, second, third, fourth]) = reservations();
    drop(first);
    let mut first = initialize(30, addresses).unwrap();
    drop(second);
    event_loop(&mut first).unwrap();
    assert_eq!(
        first.outgoing.len(),
        1,
        "retry a send before its recipient starts"
    );
    let second = NetworkNode::bind(0, addresses).unwrap();
    drop(third);
    let third = NetworkNode::bind(20, addresses).unwrap();
    drop(fourth);
    let fourth = NetworkNode::bind(10, addresses).unwrap();
    let mut nodes = [first, second, third, fourth];

    let deadline = Instant::now() + Duration::from_secs(8);
    let mut started_rectification = [false; BOOTSTRAP_NODES];
    while !nodes
        .iter()
        .zip(started_rectification)
        .all(|(node, started)| node.host.next_request_id >= 4 && started)
    {
        assert!(
            Instant::now() < deadline,
            "every node should complete TCP maintenance"
        );
        for (node, started) in nodes.iter_mut().zip(&mut started_rectification) {
            node.step().0.unwrap();
            *started |= matches!(
                node.host.pending_request,
                Some((_, Message::RectifyRequest { .. }))
            );
        }
        thread::sleep(Duration::from_millis(2));
    }

    for (node, (successors, predecessor)) in nodes.iter().zip([
        ([0, 10, 20], 20),
        ([10, 20, 30], 30),
        ([30, 0, 10], 10),
        ([20, 30, 0], 0),
    ]) {
        assert_eq!(node.host.successors.map(|id| id.value), successors);
        assert_eq!(node.host.predecessor.value, predecessor);
    }
}

#[test]
fn reads_a_packet_across_iterations() {
    let (addresses, [local, _peer, _third, _fourth]) = reservations();
    drop(local);
    let mut node = initialize(30, addresses).unwrap();
    let mut stream = TcpStream::connect(addresses[0].1).unwrap();
    let packet = Packet {
        src: HostID::new(0),
        dst: HostID::new(30),
        msg: Message::StabilizeFromSuccessorReq { request_id: 7 },
    };
    let frame = wire::encode(packet).unwrap();
    stream.write_all(&frame[..10]).unwrap();
    let deadline = Instant::now() + Duration::from_secs(3);
    loop {
        node.poll_incoming().0.unwrap();
        assert!(node.outgoing.is_empty());
        if node
            .socket
            .incoming
            .front()
            .is_some_and(|incoming| incoming.received == 10)
        {
            break;
        }
        assert!(
            Instant::now() < deadline,
            "the initial fragment should arrive"
        );
        thread::sleep(Duration::from_millis(2));
    }
    stream.write_all(&frame[10..]).unwrap();
    while node.outgoing.is_empty() {
        assert!(
            Instant::now() < deadline,
            "the rest of the frame should arrive"
        );
        node.poll_incoming().0.unwrap();
        thread::sleep(Duration::from_millis(2));
    }
    assert!(matches!(
        node.outgoing[0].frame.packet.msg,
        Message::StabilizeFromSuccessorReply { request_id: 7, .. }
    ));
}

#[test]
fn a_reply_and_the_next_stabilization_take_separate_steps() {
    let (addresses, [local, _peer, _third, _fourth]) = reservations();
    drop(local);
    let mut node = NetworkNode::bind(30, addresses).unwrap();
    node.step().0.unwrap();
    assert_eq!(node.host.next_request_id, 1);
    assert!(node.host.pending_request.is_some());

    // Make stabilization due while the node is still waiting on its reply.
    node.socket
        .defer_stabilization(Instant::now() - Duration::from_secs(1));
    let mut stream = TcpStream::connect(addresses[0].1).unwrap();
    let reply = Packet {
        src: HostID::new(0),
        dst: HostID::new(30),
        msg: Message::StabilizeFromSuccessorReply {
            request_id: 0,
            succ_list: [10, 20, 30].map(HostID::new),
            prdc: HostID::new(30),
        },
    };
    stream.write_all(&wire::encode(reply).unwrap()).unwrap();
    let deadline = Instant::now() + Duration::from_secs(3);
    while node.host.next_request_id == 1 {
        assert!(
            Instant::now() < deadline,
            "the stabilization reply should arrive"
        );
        node.step().0.unwrap();
        thread::sleep(Duration::from_millis(2));
    }
    assert_eq!(
        node.host.next_request_id, 2,
        "handling the reply emits a rectify trigger"
    );
    assert!(node.host.pending_request.is_none());

    node.step().0.unwrap();
    assert_eq!(node.host.next_request_id, 3);
    assert!(matches!(
        node.host.pending_request,
        Some((_, Message::StabilizeFromSuccessorReq { request_id: 2 }))
    ));
}

#[test]
fn wire_frames_round_trip_and_reject_invalid_positions() {
    let succ_list = [20, 30, (1u64 << M) - 1].map(HostID::new);
    let candidate = HostID::new(10);
    let request_id = u64::MAX;
    for (tag, msg) in [
        Message::Empty,
        Message::StabilizeFromSuccessorReq { request_id },
        Message::StabilizeFromSuccessorReply {
            request_id,
            succ_list,
            prdc: candidate,
        },
        Message::StabilizeFromPredecessorReq { request_id },
        Message::StabilizeFromPredecessorReply {
            request_id,
            succ_list,
        },
        Message::RectifyTrigger {
            trigger_id: request_id,
        },
        Message::RectifyRequest {
            request_id,
            candidate,
        },
        Message::RectifyResponse {
            request_id,
            candidate,
        },
    ]
    .into_iter()
    .enumerate()
    {
        let frame = wire::encode(Packet {
            src: HostID::new(0),
            dst: candidate,
            msg,
        })
        .unwrap();
        assert_eq!(usize::from(frame[0]), tag);
        assert_eq!(wire::encode(wire::decode(&frame).unwrap()), Some(frame));
    }

    let packet = Packet {
        src: HostID::new(0),
        dst: candidate,
        msg: Message::StabilizeFromSuccessorReply {
            request_id,
            succ_list,
            prdc: candidate,
        },
    };
    let mut invalid = wire::encode(packet).unwrap();
    invalid[25..33].copy_from_slice(&(1u64 << M).to_be_bytes());
    assert!(wire::decode(&invalid).is_none());
    invalid = wire::encode(packet).unwrap();
    invalid[0] = u8::MAX;
    assert!(wire::decode(&invalid).is_none());
    assert!(wire::encode(Packet {
        msg: Message::LookupRequest { request_id },
        ..packet
    })
    .is_none());
    assert!(wire::encode(Packet {
        msg: Message::LookupReply {
            request_id,
            successor: candidate
        },
        ..packet
    })
    .is_none());
}

#[test]
fn rejects_invalid_bootstrap_tables() {
    let (_, listeners) = reservations();
    let mut addresses =
        std::array::from_fn(|index| (index as u64, listeners[index].local_addr().unwrap()));
    assert_eq!(
        initialize(4, addresses).err().unwrap().kind(),
        ErrorKind::InvalidInput
    );
    addresses[3].0 = 1u64 << M;
    assert_eq!(
        initialize(0, addresses).err().unwrap().kind(),
        ErrorKind::InvalidInput
    );
    addresses[3].0 = addresses[0].0;
    assert_eq!(
        initialize(0, addresses).err().unwrap().kind(),
        ErrorKind::InvalidInput
    );
    addresses[3].0 = 3;
    addresses[3].1 = addresses[0].1;
    assert_eq!(
        initialize(0, addresses).err().unwrap().kind(),
        ErrorKind::InvalidInput
    );
}
