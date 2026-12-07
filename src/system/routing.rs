//! Ownership and routing along immediate successor edges.

use super::{SpecExecution, SpecState, SystemAction};
use crate::hosts::{routing::owner_on_edge, HostAction, LookupStatus, Message};
use crate::ring::{between, clockwise_order, clockwise_rank, HostID};
use vstd::prelude::*;

verus! {

impl SpecState {
    /// The first live member in the clockwise order starting at the key.
    pub(crate) open spec fn is_key_owner(self, key: HostID, owner: HostID) -> bool {
        self.is_member(owner)
            && (forall |member: HostID| #[trigger] self.is_member(member)
                ==> clockwise_rank(key, owner) <= clockwise_rank(key, member))
    }

    pub(crate) proof fn key_owner_is_unique(self, key: HostID, a: HostID, b: HostID)
        requires self.is_key_owner(key, a), self.is_key_owner(key, b),
        ensures a == b,
    {
        assert(clockwise_rank(key, a) == clockwise_rank(key, b));
    }

    pub(crate) open spec fn first_successor(self, member: HostID) -> HostID {
        self.host_states.index(member).successors()[0]
    }

    pub(crate) open spec fn is_immediate_successor(
        self, member: HostID, successor: HostID,
    ) -> bool {
        self.is_member(successor)
            && (forall |other: HostID| #[trigger] between(member, other, successor)
                ==> !self.is_member(other))
    }

    /// Zero clockwise distance is minimal.
    pub(crate) proof fn exact_member_owns_key(self, key: HostID)
        requires self.is_member(key),
        ensures self.is_key_owner(key, key),
    {
    }

    /// The successor owns keys in the clockwise interval (member, successor].
    pub(crate) proof fn successor_owns_keys_on_edge(
        self, member: HostID, successor: HostID, key: HostID,
    )
        requires
            self.is_immediate_successor(member, successor),
            key != member,
            key == successor || between(member, key, successor),
        ensures self.is_key_owner(key, successor),
    {
        if key == successor {
            self.exact_member_owns_key(key);
        } else {
            clockwise_order(key, member, key, successor);
            assert(clockwise_rank(key, successor) <= clockwise_rank(key, member));
            assert forall |other: HostID| #[trigger] self.is_member(other) implies
                clockwise_rank(key, successor) <= clockwise_rank(key, other) by {
                if clockwise_rank(key, other) < clockwise_rank(key, successor) {
                    clockwise_order(key, member, other, successor);
                    assert(between(member, other, successor));
                }
            };
        }
    }
}

impl SpecExecution {
    /// A completed lookup owns the key when its final reply describes an ideal ring
    /// with the same live membership as at completion.
    pub(crate) proof fn completed_lookup_returns_owner(
        self, receive: nat, origin: nat, requester: HostID, key: HostID, owner: HostID,
    )
        requires
            self.valid_step_at(receive), self.valid_step_at(origin),
            (self.actions)(receive) matches SystemAction::Host {
                id, action: HostAction::HandlePacket { packet }, received_from: Some(sent_at), ..
            } && id == requester && sent_at == origin && packet.msg is LookupReply,
            self.trace(receive).host_states.index(requester).lookup matches LookupStatus::Waiting {
                key: query, ..
            } && query == key,
            self.trace(receive + 1).host_states.index(requester).lookup == LookupStatus::Found(owner),
            self.trace(origin).is_ideal(),
            forall |id: HostID| #[trigger] self.trace(receive + 1).is_member(id)
                == self.trace(origin).is_member(id),
        ensures self.trace(receive + 1).is_key_owner(key, owner),
    {
        let received = (self.actions)(receive);
        let packet = match received {
            SystemAction::Host { action: HostAction::HandlePacket { packet }, .. } => packet,
            _ => {
                assert(false);
                return;
            },
        };
        let successor = match packet.msg {
            Message::LookupReply { successor, .. } => successor,
            _ => {
                assert(false);
                return;
            },
        };
        let before_receive = self.trace(receive);
        let after_receive = self.trace(receive + 1);
        assert(after_receive.next_with_action(before_receive, received));
        assert(owner_on_edge(packet.src, key, successor) == Some(owner));

        let sent = (self.actions)(origin);
        assert(sent.sent_packet() == Some(packet));
        let (id, action) = match sent {
            SystemAction::Host { id, action, .. } => (id, action),
            _ => {
                assert(false);
                return;
            },
        };
        let before_send = self.trace(origin);
        let after_send = self.trace(origin + 1);
        assert(after_send.next_with_action(before_send, sent));
        after_send.host_states.index(id).sent_lookup_reply_reports_successor(
            &before_send.host_states.index(id), before_send.host_states, action, packet,
        );
        assert(packet.src == id);
        if id == key {
            before_send.exact_member_owns_key(key);
        } else {
            before_send.ideal_first_successor(id);
            before_send.successor_owns_keys_on_edge(id, successor, key);
        }
        assert(before_send.is_key_owner(key, owner));
        assert(after_receive.is_member(owner));
        assert forall |member: HostID| #[trigger] after_receive.is_member(member) implies (
            clockwise_rank(key, owner) <= clockwise_rank(key, member)
        ) by {
            assert(before_send.is_member(member));
        };
    }
}

} // verus!
