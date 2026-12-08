//! Host protocol transitions for successor queries.

use super::{HostAction, HostState, LookupStatus, Message, Packet};
#[cfg(verus_keep_ghost)]
use crate::ring::between;
use crate::ring::HostID;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn owner_on_edge(member: HostID, key: HostID, successor: HostID) -> Option<HostID> {
    if member == key {
        Some(member)
    } else if key == successor || between(member, key, successor) {
        Some(successor)
    } else {
        None
    }
}

impl HostState {
    pub(crate) proof fn sent_lookup_reply_reports_successor(
        &self, before: &Self, hosts: Map<HostID, HostState>, action: HostAction, reply: Packet,
    )
        requires self.step_with_action(before, hosts, action, Some(reply)), reply.msg is LookupReply,
        ensures
            before.is_live,
            self.id == before.id,
            reply.src == before.id,
            reply.msg matches Message::LookupReply { successor, .. } ==> successor == before.successors[0],
    {
    }

    pub(crate) open spec fn matches_lookup(&self, peer: HostID, request_id: nat) -> bool {
        match self.lookup {
            LookupStatus::Waiting { peer: expected, request_id: id, .. } =>
                peer == expected && request_id == id,
            _ => false,
        }
    }

    pub(crate) open spec fn send_lookup(
        &self, peer: HostID, key: HostID, remaining: nat,
    ) -> (Self, Option<Packet>) {
        let request_id = self.next_lookup_id;
        let next = Self {
            lookup: LookupStatus::Waiting { peer, key, request_id, remaining },
            next_lookup_id: request_id + 1,
            ..*self
        };
        (next, Some(Packet { src: self.id, dst: peer, msg: Message::LookupRequest { request_id } }))
    }

    pub(crate) open spec fn begin_lookup(
        &self, start: HostID, key: HostID, limit: nat,
    ) -> Option<(Self, Option<Packet>)> {
        if self.is_live && !(self.lookup is Waiting) && limit > 0 {
            Some(self.send_lookup(start, key, limit))
        } else {
            None
        }
    }

    pub(crate) open spec fn lookup_response(&self, src: HostID, dst: HostID, request_id: nat) -> Option<Packet> {
        if self.is_live && dst == self.id && self.successors.len() > 0 {
            Some(Packet { src: self.id, dst: src, msg: Message::LookupReply {
                request_id, successor: self.successors[0],
            } })
        } else {
            None
        }
    }

    pub(crate) open spec fn accept_lookup_reply(
        &self, src: HostID, dst: HostID, request_id: nat, successor: HostID,
    ) -> Option<(Self, Option<Packet>)> {
        match self.lookup {
            LookupStatus::Waiting { peer, key, request_id: id, remaining }
                if self.is_live && dst == self.id && src == peer && request_id == id => {
                if let Some(owner) = owner_on_edge(src, key, successor) {
                    Some((Self { lookup: LookupStatus::Found(owner), ..*self }, None))
                } else if remaining > 1 {
                    Some(self.send_lookup(successor, key, (remaining - 1) as nat))
                } else {
                    Some((Self { lookup: LookupStatus::Incomplete, ..*self }, None))
                }
            },
            _ => None,
        }
    }

    pub(crate) open spec fn lookup_timeout(&self, request_id: nat) -> Option<(Self, Option<Packet>)> {
        if self.is_live && (self.lookup matches LookupStatus::Waiting { request_id: id, .. }
            && id == request_id)
        {
            Some((Self { lookup: LookupStatus::Incomplete, ..*self }, None))
        } else {
            None
        }
    }
}

} // verus!
