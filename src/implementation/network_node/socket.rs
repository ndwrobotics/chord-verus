//! Trusted operating-system I/O and the ghost transport boundary.

use super::{wire, QueuedSend, TaggedPacket, BOOTSTRAP_NODES};
use crate::{
    implementation::Packet,
    ring::{HostID, M},
};
use std::{
    collections::VecDeque,
    io::{self, ErrorKind, Read, Write},
    net::{SocketAddr, TcpListener, TcpStream},
    thread,
    time::{Duration, Instant},
};
use vstd::prelude::*;

const STABILIZE_INTERVAL: Duration = Duration::from_millis(250);
const IO_TIMEOUT: Duration = Duration::from_millis(50);
const POLL_INTERVAL: Duration = Duration::from_millis(10);

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct IoErrorSpec(io::Error);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct SocketAddrSpec(SocketAddr);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct InstantSpec(Instant);

#[verifier::external_body]
pub(super) struct SocketNode {
    addresses: [(u64, SocketAddr); BOOTSTRAP_NODES],
    listener: TcpListener,
    pub(super) incoming: VecDeque<Incoming>,
    next_stabilize: Instant,
}

impl SocketNode {
    #[verifier::external_body]
    pub(super) fn bind(
        local_id: u64,
        mut members: [(u64, SocketAddr); BOOTSTRAP_NODES],
    ) -> (result: io::Result<(Self, [HostID; BOOTSTRAP_NODES], usize)>)
        ensures result matches Ok((_, ids, index)) ==>
            index < BOOTSTRAP_NODES && ids@[index as int].value == local_id
                && ids@[0].value < ids@[1].value < ids@[2].value < ids@[3].value
                && ids@.map_values(|id: HostID| id.value).to_set()
                    == members@.map_values(|member: (u64, SocketAddr)| member.0).to_set(),
    {
        members.sort_unstable_by_key(|(id, _)| *id);
        for (index, &(id, address)) in members.iter().enumerate() {
            if id >= 1u64 << M || address.port() == 0 || address.ip().is_unspecified() {
                return Err(io::Error::new(
                    ErrorKind::InvalidInput,
                    "invalid member ID or address",
                ));
            }
            if members[..index]
                .iter()
                .any(|&(other_id, other_address)| id == other_id || address == other_address)
            {
                return Err(io::Error::new(
                    ErrorKind::InvalidInput,
                    "duplicate member ID or address",
                ));
            }
        }
        let local = members
            .iter()
            .position(|&(id, _)| id == local_id)
            .ok_or_else(|| {
                io::Error::new(
                    ErrorKind::InvalidInput,
                    "local ID missing from member table",
                )
            })?;
        let listener = TcpListener::bind(members[local].1)?;
        listener.set_nonblocking(true)?;
        let ids = members.map(|(id, _)| HostID::new(id));
        Ok((Self {
            addresses: members,
            listener,
            incoming: VecDeque::new(),
            next_stabilize: Instant::now(),
        }, ids, local))
    }

    /// The abstract TCP environment supplies the local index of the exact
    /// queued send that produced the decoded frame. A replay keeps its origin.
    #[verifier::external_body]
    pub(super) fn poll(&mut self) -> (result: io::Result<Option<TaggedPacket>>)
        ensures result matches Ok(Some(received)) ==> received.occurrence@.host == received.packet.src.value,
    {
        match self.listener.accept() {
            Ok((stream, _)) => {
                stream.set_nonblocking(true)?;
                self.incoming.push_back(Incoming {
                    stream,
                    frame: [0; wire::FRAME_LEN],
                    received: 0,
                });
            }
            Err(err) if matches!(err.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {}
            Err(err) => return Err(err),
        }

        let Some(mut incoming) = self.incoming.pop_front() else {
            return Ok(None);
        };
        if incoming.poll() {
            self.incoming.push_back(incoming);
        } else if incoming.received == wire::FRAME_LEN {
            if let Some(packet) = wire::decode(&incoming.frame) {
                return Ok(Some(TaggedPacket { packet, occurrence: Ghost::assume_new() }));
            }
        }
        Ok(None)
    }

    #[verifier::external_body]
    pub(super) fn knows(&self, id: HostID) -> bool {
        self.address_of(id).is_some()
    }

    #[verifier::external_body]
    pub(super) fn stabilization_due(&self) -> Option<Instant> {
        let now = Instant::now();
        (now >= self.next_stabilize).then_some(now)
    }

    #[verifier::external_body]
    pub(super) fn defer_stabilization(&mut self, now: Instant) {
        self.next_stabilize = now + STABILIZE_INTERVAL;
    }

    /// One attempt to transmit this logical send. A failure lets the caller
    /// retry the same packet with the same ghost identity.
    #[verifier::external_body]
    pub(super) fn try_send(&self, outgoing: QueuedSend) -> io::Result<bool>
        requires outgoing.witness@.identifies(outgoing.frame.packet, outgoing.frame.occurrence@),
    {
        let packet = outgoing.frame.packet;
        let address = self.address_of(packet.dst).ok_or_else(|| {
            io::Error::new(ErrorKind::InvalidData, "packet destination missing from member table")
        })?;
        Ok(send(address, packet).is_ok())
    }
}

#[verifier::external_body]
pub(super) fn sleep() {
    thread::sleep(POLL_INTERVAL);
}

#[verifier::external_body]
pub(super) fn counter_exhausted() -> io::Error {
    io::Error::other("Chord request counter exhausted")
}

} // verus!

impl SocketNode {
    fn address_of(&self, id: HostID) -> Option<SocketAddr> {
        self.addresses
            .iter()
            .find(|&&(candidate, _)| candidate == id.value)
            .map(|&(_, address)| address)
    }
}

pub(super) struct Incoming {
    stream: TcpStream,
    frame: wire::Frame,
    pub(super) received: usize,
}

impl Incoming {
    /// Returns whether this connection still has a partial frame to read.
    fn poll(&mut self) -> bool {
        match self.stream.read(&mut self.frame[self.received..]) {
            Ok(0) => false,
            Ok(count) => {
                self.received += count;
                self.received < wire::FRAME_LEN
            }
            Err(err) => matches!(err.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted),
        }
    }
}

fn send(address: SocketAddr, packet: Packet) -> io::Result<()> {
    let frame = wire::encode(packet).ok_or_else(|| {
        io::Error::new(
            ErrorKind::InvalidData,
            "packet has no TCP wire representation",
        )
    })?;
    let mut stream = TcpStream::connect_timeout(&address, IO_TIMEOUT)?;
    stream.set_write_timeout(Some(IO_TIMEOUT))?;
    stream.write_all(&frame)
}
