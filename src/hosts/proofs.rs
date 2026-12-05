use super::*;
use crate::ring::M;
use vstd::prelude::*;

verus! {

impl HostState {
    pub(crate) proof fn start_stabilization_requests_first_successor(
        &self, prev: &Self, hosts: Map<HostID, HostState>, sent: Option<Packet>,
    )
        requires self.step_with_action(prev, hosts, HostAction::StartStabilize, sent),
        ensures
            prev.pending_successor_request().is_none(),
            prev.pending_predecessor_request().is_none(),
            prev.pending_rectify_candidate().is_none(),
            prev.pending_rectify_request().is_none(),
            self.pending_successor_request() == Some((prev.successors()[0], prev.request_counter())),
    {
    }

    pub(crate) proof fn host_action_preserves_request_counter(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
    )
        requires self.step_with_action(prev, hosts, action, sent),
        ensures self.request_counter() >= prev.request_counter(),
    {
    }

    pub(crate) proof fn sent_query_uses_allocated_id(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Packet,
    )
        requires self.step_with_action(prev, hosts, action, Some(sent)), sent.query_id().is_some(),
        ensures
            sent.endpoints().0 == self.id(),
            sent.query_id().unwrap() < self.request_counter(),
    {
    }

    pub(crate) proof fn sent_rectify_trigger_uses_allocated_id(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Packet,
    )
        requires self.step_with_action(prev, hosts, action, Some(sent)), sent.rectify_trigger().is_some(),
        ensures
            prev.is_live(),
            sent.rectify_trigger() == Some((self.id(), prev.request_counter())),
            self.request_counter() == prev.request_counter() + 1,
    {
    }

    pub(crate) proof fn host_action_keeps_handled_rectify_trigger(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
        trigger: (HostID, nat),
    )
        requires self.step_with_action(prev, hosts, action, sent), prev.handled_rectify_trigger(trigger),
        ensures self.handled_rectify_trigger(trigger),
    {
        broadcast use vstd::set::group_set_lemmas;
    }

    pub(crate) proof fn newly_recorded_rectify_trigger(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
        trigger: (HostID, nat),
    )
        requires
            self.step_with_action(prev, hosts, action, sent),
            !prev.handled_rectify_trigger(trigger), self.handled_rectify_trigger(trigger),
        ensures action matches HostAction::HandlePacket { packet } && packet.rectify_trigger() == Some(trigger),
    {
        broadcast use vstd::set::group_set_lemmas;
    }

    pub(crate) proof fn discarded_rectify_trigger_was_recorded(
        &self, prev: &Self, hosts: Map<HostID, HostState>, packet: Packet, sent: Option<Packet>,
    )
        requires self.step_with_action(prev, hosts, HostAction::DiscardDuplicateRectifyTrigger { packet }, sent),
        ensures
            packet.endpoints().1 == self.id(), packet.rectify_trigger().is_some(),
            prev.handled_rectify_trigger(packet.rectify_trigger().unwrap()),
    {
    }

    pub(crate) proof fn stale_reply_is_not_rectify_trigger(
        &self, prev: &Self, hosts: Map<HostID, HostState>, packet: Packet, sent: Option<Packet>,
    )
        requires self.step_with_action(prev, hosts, HostAction::DiscardStaleReply { packet }, sent),
        ensures packet.rectify_trigger().is_none(),
    {
    }

    pub(crate) proof fn handled_rectify_trigger_effect(
        &self, prev: &Self, hosts: Map<HostID, HostState>, packet: Packet, sent: Option<Packet>,
    )
        requires
            self.step_with_action(prev, hosts, HostAction::HandlePacket { packet }, sent),
            packet.rectify_trigger().is_some(),
        ensures
            packet.endpoints().1 == self.id(),
            !prev.handled_rectify_trigger(packet.rectify_trigger().unwrap()),
            self.handled_rectify_trigger(packet.rectify_trigger().unwrap()),
            self.pending_rectify_request() == Some((
                prev.predecessor(), prev.request_counter(), packet.endpoints().0,
            )),
    {
        broadcast use vstd::set::group_set_lemmas;
    }

    pub(crate) proof fn pending_rectify_candidate_origin_step(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
        candidate: HostID,
    )
        requires
            self.step_with_action(prev, hosts, action, sent),
            self.is_live(), self.pending_rectify_candidate() == Some(candidate),
        ensures
            prev.is_live() && prev.pending_rectify_candidate() == Some(candidate)
                || (action matches HostAction::HandlePacket { packet }
                    && packet.rectify_trigger().is_some()
                    && packet.rectify_trigger().unwrap().0 == candidate),
    {
    }

    pub(crate) proof fn rectify_installation_effect(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
    )
        requires self.step_with_action(prev, hosts, action, sent),
        ensures
            prev.rectify_installation(action) matches Some(candidate) ==> {
                prev.is_live() && self.is_live() && self.predecessor() == candidate
                    && prev.pending_rectify_candidate() == Some(candidate)
                    && self.pending_rectify_candidate().is_none()
            },
            prev.is_live() && self.is_live() && self.predecessor() != prev.predecessor()
                ==> prev.rectify_installation(action) == Some(self.predecessor()),
    {
    }

    pub(crate) proof fn sent_query_reply_answers_request(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Packet,
    )
        requires self.step_with_action(prev, hosts, action, Some(sent)), sent.reply_id().is_some(),
        ensures
            prev.is_live(),
            sent.endpoints().0 == self.id(),
            action.received_packet().is_some(),
            action.received_packet().unwrap().endpoints() == (sent.endpoints().1, sent.endpoints().0),
            action.received_packet().unwrap().query_id() == sent.reply_id(),
            sent.stabilization_reply() matches Some((_, snapshot)) ==> snapshot == prev.successors(),
            sent.message() matches Message::StabilizeFromSuccessorReply { prdc, .. }
                ==> prdc == prev.predecessor(),
    {
    }

    pub(crate) proof fn successor_response_has_snapshot(
        &self, requester: HostID, request_id: nat, reply: Packet,
    )
        requires self.stabilize_from_successor_response(requester, self.id(), request_id) == Some(reply),
        ensures reply.stabilization_reply() == Some((self.id(), self.successors())),
    {
    }

    /// A stabilization response leaves the sender live with the list it sent.
    pub(crate) proof fn sent_stabilization_reply_preserves_sender(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction,
        packet: Packet, responder: HostID, snapshot: Seq<HostID>,
    )
        requires
            self.step_with_action(prev, hosts, action, Some(packet)),
            packet.stabilization_reply() == Some((responder, snapshot)),
        ensures self.id() == responder, self.is_live(), self.successors() == snapshot,
    {
    }

    pub(crate) proof fn completed_successor_request_effect(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
        peer: HostID, request_id: nat,
    )
        requires
            self.step_with_action(prev, hosts, action, sent),
            prev.is_live(), self.is_live(),
            prev.pending_successor_request() == Some((peer, request_id)),
            self.pending_successor_request() != Some((peer, request_id)),
        ensures
            if action is Timeout {
                prev.successors().len() > 0 && peer == prev.successors()[0]
                    && !(hosts.contains_key(peer) && hosts.index(peer).is_live())
                    && self.successors() == prev.successors().skip(1).push(prev.successors().last().clockwise_next())
            } else {
                action is HandlePacket && action.received_packet().is_some()
                    && action.received_packet().unwrap().message() is StabilizeFromSuccessorReply
                    && action.received_packet().unwrap().endpoints() == (peer, self.id())
                    && action.received_packet().unwrap().reply_id() == Some(request_id)
                    && self.successors().len() > 0 && self.successors()[0] == peer
                    && (action.received_packet().unwrap().stabilization_reply() matches Some((_, snapshot))
                        && snapshot.len() == R
                        && self.successors() == seq![peer] + snapshot.take((R - 1) as int))
            },
    {
        broadcast use vstd::seq::group_seq_axioms;
        assert(seq![peer][0] == peer);
    }

    pub(crate) proof fn successor_reply_continues_stabilization(
        &self, prev: &Self, hosts: Map<HostID, HostState>, packet: Packet, sent: Option<Packet>,
    )
        requires
            self.step_with_action(prev, hosts, HostAction::HandlePacket { packet }, sent),
            packet.message() is StabilizeFromSuccessorReply,
        ensures
            packet.message() matches Message::StabilizeFromSuccessorReply { prdc, .. } ==> {
                let peer = packet.endpoints().0;
                if between(self.id(), prdc, peer) {
                    self.pending_predecessor_request() == Some(prdc)
                } else {
                    sent.is_some() && sent.unwrap().rectify_trigger().is_some()
                        && sent.unwrap().endpoints() == (self.id(), peer)
                }
            },
    {
    }

    pub(crate) proof fn completed_predecessor_request_effect(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
        peer: HostID,
    )
        requires
            self.step_with_action(prev, hosts, action, sent),
            prev.is_live(), self.is_live(),
            prev.pending_predecessor_request() == Some(peer), self.pending_predecessor_request() != Some(peer),
        ensures
            if action is Timeout {
                !(hosts.contains_key(peer) && hosts.index(peer).is_live())
                    && sent.is_some() && sent.unwrap().rectify_trigger().is_some()
                    && sent.unwrap().endpoints() == (self.id(), prev.successors()[0])
            } else {
                self.successors()[0] == peer
            },
    {
        broadcast use vstd::seq::group_seq_axioms;
        assert(seq![peer][0] == peer);
    }

    pub(crate) proof fn completed_rectify_request_effect(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
        request: (HostID, nat, HostID),
    )
        requires
            self.step_with_action(prev, hosts, action, sent),
            prev.is_live(), self.is_live(),
            prev.pending_rectify_request() == Some(request), self.pending_rectify_request() != Some(request),
        ensures
            prev.predecessor() == request.0,
            if action is Timeout {
                self.predecessor() == request.2
            } else {
                action is HandlePacket && action.received_packet().is_some()
                    && action.received_packet().unwrap().message() is RectifyResponse
                    && action.received_packet().unwrap().endpoints() == (prev.predecessor(), self.id())
                    && action.received_packet().unwrap().reply_id() == Some(request.1)
                    && (between(prev.predecessor(), request.2, self.id()) ==> self.predecessor() == request.2)
            },
    {
    }

    pub(crate) proof fn live_step_predecessor_effect(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
    )
        requires
            self.step_with_action(prev, hosts, action, sent), prev.is_live(), self.is_live(),
            self.predecessor() != prev.predecessor(),
        ensures
            prev.rectify_installation(action) == Some(self.predecessor()),
            if action is Timeout {
                !(hosts.contains_key(prev.predecessor()) && hosts.index(prev.predecessor()).is_live())
            } else {
                between(prev.predecessor(), self.predecessor(), self.id())
            },
    {
    }

    pub(crate) proof fn valid_id_and_successors(&self)
        requires self.has_valid_positions(),
        ensures
            self.id().well_formed(),
            forall |i: int| 0 <= i < self.successors().len()
                ==> (#[trigger] self.successors()[i]).well_formed(),
    {
    }

    pub(crate) proof fn registration_is_inactive(&self)
        requires self.init(),
        ensures !self.is_live(), self.pending_stabilization_is_closer(), self.pending_rectify_candidate().is_none(),
    {
    }

    pub(crate) proof fn idle_has_closer_pending_stabilization(&self)
        requires self.pending_request.is_none(),
        ensures self.pending_stabilization_is_closer(),
    {
    }

    pub(crate) proof fn initial_request_state_has_closer_pending_stabilization(&self)
        requires self.has_initial_request_state(),
        ensures self.pending_stabilization_is_closer(),
    {
    }

    pub(crate) proof fn initial_request_state_has_no_rectify_candidate(&self)
        requires self.has_initial_request_state(),
        ensures self.pending_rectify_candidate().is_none(),
    {
    }

    pub(crate) proof fn initial_request_state_has_no_recorded_trigger(&self, trigger: (HostID, nat))
        requires self.has_initial_request_state() || self.init(),
        ensures !self.handled_rectify_trigger(trigger),
    {
        broadcast use vstd::set::group_set_lemmas;
    }

    pub(crate) proof fn step_keeps_closer_pending_stabilization(
        &self, prev: &Self, hosts: Map<HostID, HostState>, received: Option<Packet>,
        sent: Option<Packet>,
    )
        requires
            prev.pending_stabilization_is_closer(),
            self.step(prev, hosts, received, sent),
        ensures self.pending_stabilization_is_closer(),
    {
        broadcast use vstd::seq::group_seq_axioms;
    }

    pub(crate) proof fn live_step_successor_effect(
        &self, prev: &Self, hosts: Map<HostID, HostState>, received: Option<Packet>,
        sent: Option<Packet>,
    )
        requires
            prev.is_live(),
            self.is_live(),
            prev.pending_stabilization_is_closer(),
            self.step(prev, hosts, received, sent),
        ensures
            self.successors() == prev.successors() || (
                prev.successors().len() > 0 && (
                    if received.is_none() {
                        let old_head = prev.successors()[0];
                        !(hosts.contains_key(old_head) && hosts.index(old_head).is_live())
                            && self.successors()
                                == prev.successors().skip(1).push(prev.successors().last().clockwise_next())
                    } else {
                        received.unwrap().stabilization_reply() matches Some((peer, snapshot))
                            && (peer == prev.successors()[0]
                                || between(prev.id(), peer, prev.successors()[0]))
                            && snapshot.len() == R
                            && self.successors() == seq![peer] + snapshot.take((R - 1) as int)
                    }
                )
            ),
    {
    }

    pub(crate) proof fn live_step_preserves_live_successor(
        &self, prev: &Self, hosts_before: Map<HostID, HostState>, received: Option<Packet>,
        sent: Option<Packet>,
    )
        requires
            prev.is_live(), self.is_live(),
            self.step(prev, hosts_before, received, sent),
            has_live_successor(hosts_before, prev.successors()),
        ensures has_live_successor(hosts_before, self.successors()),
    {
        if self.successors() != prev.successors() {
            let action = choose |action: HostAction| {
                !action.is_discard() && action.received_packet() == received
                    && #[trigger] self.step_with_action(prev, hosts_before, action, sent)
            };
            if action is Timeout {
                broadcast use vstd::seq::group_seq_axioms;

                let old = prev.successors();
                let live = choose |id: HostID| #[trigger] old.contains(id)
                    && hosts_before.contains_key(id) && hosts_before.index(id).is_live();
                let index = old.lemma_contains_to_index(live);
                assert(self.successors() == old.skip(1).push(old.last().clockwise_next()));
                assert(!hosts_before.contains_key(old[0]) || !hosts_before.index(old[0]).is_live());
                assert(index > 0);
                assert(self.successors()[index - 1] == live);
                assert(self.successors().contains(live));
            }
        }
    }

    /// An unusable matching stabilization reply leaves a query eligible for timeout.
    pub(crate) proof fn unusable_stabilization_reply_can_timeout(
        &self, hosts_before: Map<HostID, HostState>, packet: Packet,
    )
        requires
            self.is_live(), packet.dst == self.id(),
            self.successors().len() > 0,
            !self.is_stale_reply(packet),
            packet.stabilization_reply() matches Some((peer, snapshot))
                && !has_live_successor(hosts_before, seq![peer] + snapshot.take((R - 1) as int)),
            packet.msg is StabilizeFromSuccessorReply ==> packet.src == self.successors()[0],
        ensures
            self.handle_timeout(hosts_before).is_some(),
            forall |next: HostState, sent: Option<Packet>|
                !#[trigger] next.step_with_action(
                    self, hosts_before, HostAction::HandlePacket { packet }, sent,
                ),
    {
        broadcast use vstd::seq::group_seq_axioms;

        let (peer, snapshot) = packet.stabilization_reply().unwrap();
        let successors = seq![peer] + snapshot.take((R - 1) as int);
        assert(seq![peer][0] == peer);
        assert(successors[0] == peer);
        assert(successors.contains(peer));
    }

    pub(crate) proof fn live_first_successor_moves_closer(
        &self, prev: &Self, hosts: Map<HostID, HostState>, action: HostAction, sent: Option<Packet>,
    )
        requires
            self.step_with_action(prev, hosts, action, sent), prev.is_live(), self.is_live(),
            prev.pending_stabilization_is_closer(),
            prev.successors().len() > 0,
            hosts.contains_key(prev.successors()[0]), hosts.index(prev.successors()[0]).is_live(),
            self.successors()[0] != prev.successors()[0],
        ensures between(prev.id(), self.successors()[0], prev.successors()[0]),
    {
        broadcast use vstd::seq::group_seq_axioms;

        let received = action.received_packet();
        self.action_projects_to_step(prev, hosts, action, sent);
        self.live_step_successor_effect(prev, hosts, received, sent);
        let (peer, snapshot) = received.unwrap().stabilization_reply().unwrap();
        assert(self.successors() == seq![peer] + snapshot.take((R - 1) as int));
        assert(seq![peer][0] == peer);
    }
}

proof fn host_step_preserves_request_sequence(
    prev: HostState,
    next: HostState,
    hosts_before: Map<HostID, HostState>,
    received: Option<Packet>,
    sent: Option<Packet>,
)
    requires next.step(&prev, hosts_before, received, sent),
    ensures next.id == prev.id, next.next_request_id >= prev.next_request_id,
{
    let action = choose |action: HostAction| {
        !action.is_discard()
            && action.received_packet() == received
            && #[trigger] next.step_with_action(&prev, hosts_before, action, sent)
    };
    assert(next.step_with_action(&prev, hosts_before, action, sent));
}

proof fn join_uses_live_pre_state_contact() {
    assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
    let contact = HostID { value: 0x7fff_ffff_ffff_ffff };
    let first = HostID { value: 2 };
    let second = HostID { value: 5 };
    let third = HostID { value: 8 };
    let joining = HostState {
        id: HostID { value: 0 },
        is_live: false,
        successors: Seq::empty(),
        predecessor: third,
        pending_request: None,
        next_request_id: 4,
        handled_rectify_triggers: Set::empty(),
    };
    let contact_state = HostState {
        id: contact,
        is_live: true,
        successors: seq![first, second, third],
        next_request_id: 0,
        ..joining
    };
    let hosts = Map::empty().insert(joining.id, joining).insert(contact, contact_state);
    let joined = HostState {
        is_live: true,
        successors: contact_state.successors,
        predecessor: contact,
        ..joining
    };

    assert(joining.join(hosts, contact) == Some(joined));
    assert(joined.step_with_action(&joining, hosts, HostAction::Join { contact }, None));
    assert(joined.step(&joining, hosts, None, None));

    let self_only = Map::empty().insert(joining.id, joining);
    let empty_join = HostState { is_live: true, ..joining };
    assert(!empty_join.step(&joining, self_only, None, None));

    let dead_contact = HostState { is_live: false, ..contact_state };
    assert(joining.join(hosts.insert(contact, dead_contact), contact).is_none());

    let at_first_successor = HostState { id: first, ..joining };
    let outside_interval = HostState { id: second, ..joining };
    assert(at_first_successor.join(hosts, contact).is_none());
    assert(outside_interval.join(hosts, contact).is_none());
}

proof fn successor_timeout_retries_across_wraparound() {
    assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
    let first = HostID { value: 5 };
    let second = HostID { value: 8 };
    let last = HostID { value: 0x7fff_ffff_ffff_ffff };
    let zero = HostID { value: 0 };
    let one = HostID { value: 1 };
    let host = HostState {
        id: HostID { value: 2 },
        is_live: true,
        successors: seq![first, second, last],
        predecessor: last,
        pending_request: None,
        next_request_id: 0,
        handled_rectify_triggers: Set::empty(),
    };
    let first_host = HostState { id: first, ..host };
    let last_host = HostState { id: last, ..host };
    let hosts = Map::empty().insert(first, first_host).insert(last, last_host);
    let (waiting, _) = host.stabilize_from_successor_req().unwrap();
    assert(waiting.handle_timeout(hosts).is_none());

    let hosts = hosts.insert(first, HostState { is_live: false, ..first_host });
    let (retry, sent) = waiting.handle_timeout(hosts).unwrap();
    assert(retry.successors =~= seq![second, last, zero]);
    let request = Message::StabilizeFromSuccessorReq { request_id: 1 };
    assert(sent == Some(Packet { src: host.id, dst: second, msg: request }));
    assert(retry.pending_request == Some((second, request)));
    assert(retry.next_request_id == 2);
    assert(retry.predecessor == host.predecessor);
    assert(retry.step_with_action(&waiting, hosts, HostAction::Timeout, sent));
    assert(!retry.step_with_action(&waiting, hosts, HostAction::StartStabilize, sent));
    assert(retry.step(&waiting, hosts, None, sent));

    let (retry_again, sent_again) = retry.handle_timeout(hosts).unwrap();
    assert(retry_again.successors =~= seq![last, zero, one]);
    let request = Message::StabilizeFromSuccessorReq { request_id: 2 };
    assert(sent_again == Some(Packet { src: host.id, dst: last, msg: request }));
    assert(retry_again.step_with_action(&retry, hosts, HostAction::Timeout, sent_again));
    assert(retry_again.handle_timeout(hosts).is_none());
}

proof fn stabilize_from_successor_across_wraparound() {
    broadcast use vstd::seq::group_seq_axioms;

    assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
    let first = HostID { value: 2 };
    let candidate = HostID { value: 0 };
    let second = HostID { value: 5 };
    let third = HostID { value: 8 };
    let last = HostID { value: 11 };
    let host = HostState {
        id: HostID { value: 0x7fff_ffff_ffff_ffff },
        is_live: true,
        successors: seq![first, third, last],
        predecessor: last,
        pending_request: None,
        next_request_id: 0,
        handled_rectify_triggers: Set::empty(),
    };
    let successor = HostState {
        id: first,
        is_live: true,
        successors: seq![second, third, last],
        predecessor: candidate,
        pending_request: None,
        next_request_id: 0,
        handled_rectify_triggers: Set::empty(),
    };

    let live_successor = Map::empty().insert(first, successor);
    let refreshed = seq![first] + successor.successors.take((R - 1) as int);
    assert(refreshed =~= seq![first, second, third]);
    assert(refreshed.contains(first));
    assert(has_live_successor(live_successor, refreshed));
    let (waiting, sent) = host.stabilize_from_successor_req().unwrap();
    let request = sent.unwrap();
    let reply = successor.stabilize_from_successor_response(request.src, request.dst, 0).unwrap();
    assert(waiting.step_with_action(&host, Map::empty(), HostAction::StartStabilize, Some(request)));
    assert(successor.step_with_action(
        &successor, Map::empty(), HostAction::HandlePacket { packet: request }, Some(reply),
    ));
    let (next, sent) = waiting.stabilize_from_successor_update(
        live_successor, reply.src, reply.dst, 0, successor.successors, successor.predecessor,
    ).unwrap();

    assert(next.successors =~= seq![first, second, third]);
    assert(next.predecessor == host.predecessor);
    assert(sent == Some(Packet {
        src: host.id,
        dst: candidate,
        msg: Message::StabilizeFromPredecessorReq { request_id: 1 },
    }));
    assert(next.step_with_action(&waiting, live_successor, HostAction::HandlePacket { packet: reply }, sent));
    assert(next.pending_request == Some((candidate, sent.unwrap().msg)));

    let (timed_out, notification) = next.handle_timeout(Map::empty()).unwrap();
    assert(timed_out == (HostState { pending_request: None, next_request_id: 3, ..next }));
    assert(notification == Some(Packet {
        src: host.id, dst: first, msg: Message::RectifyTrigger { trigger_id: 2 },
    }));
    assert(timed_out.step_with_action(&next, Map::empty(), HostAction::Timeout, notification));

    let closer = HostState { id: candidate, successors: seq![first, second, third], ..successor };
    let follow_up = sent.unwrap();
    let reply = closer.stabilize_from_predecessor_response(
        follow_up.src, follow_up.dst, 1,
    ).unwrap();
    assert(closer.step_with_action(
        &closer, Map::empty(), HostAction::HandlePacket { packet: follow_up }, Some(reply),
    ));
    next.unusable_stabilization_reply_can_timeout(Map::empty(), reply);
    let adopted = seq![candidate] + closer.successors.take((R - 1) as int);
    assert(adopted =~= seq![candidate, first, second]);
    assert(adopted.contains(first));
    assert(has_live_successor(live_successor, adopted));
    let (stabilized, notification) = next.stabilize_from_predecessor_update(
        live_successor, reply.src, reply.dst, 1, closer.successors,
    ).unwrap();
    assert(stabilized.successors =~= seq![candidate, first, second]);
    assert(stabilized.pending_request.is_none());
    let trigger = Packet { src: host.id, dst: candidate, msg: Message::RectifyTrigger { trigger_id: 2 } };
    assert(notification == Some(trigger));
    assert(stabilized.step_with_action(
        &next, live_successor, HostAction::HandlePacket { packet: reply }, Some(trigger),
    ));

    let successor = HostState { predecessor: host.id, ..successor };
    let reply = successor.stabilize_from_successor_response(request.src, request.dst, 0).unwrap();
    let trigger = Packet { src: host.id, dst: successor.id, msg: Message::RectifyTrigger { trigger_id: 1 } };
    let idle = HostState { successors: next.successors, pending_request: None, next_request_id: 2, ..waiting };
    assert(idle.step_with_action(
        &waiting, live_successor, HostAction::HandlePacket { packet: reply }, Some(trigger),
    ));

    let (waiting_again, sent_again) = idle.stabilize_from_successor_req().unwrap();
    let request_again = sent_again.unwrap();
    assert(waiting_again.step_with_action(&idle, Map::empty(), HostAction::StartStabilize, Some(request_again)));
    assert(request_again.msg == (Message::StabilizeFromSuccessorReq { request_id: 2 }));
    assert forall |following: HostState, outgoing: Option<Packet>|
        !following.step(&waiting_again, live_successor, Some(reply), outgoing) by {};
    let reply_again = successor.stabilize_from_successor_response(
        request_again.src, request_again.dst, 2,
    ).unwrap();
    let idle_again = HostState { pending_request: None, next_request_id: 4, ..waiting_again };
    let trigger_again = Packet { msg: Message::RectifyTrigger { trigger_id: 3 }, ..trigger };
    assert(idle_again.step_with_action(
        &waiting_again, live_successor, HostAction::HandlePacket { packet: reply_again }, Some(trigger_again),
    ));
}

proof fn rectify_dispatch(host: HostState, predecessor: HostState, candidate: HostID)
    requires
        host.is_live,
        predecessor.is_live,
        host.pending_request.is_none(),
        host.predecessor == predecessor.id,
        !host.handled_rectify_trigger((candidate, 0)),
        !host.handled_rectify_trigger((candidate, 1)),
{
    broadcast use vstd::set::group_set_lemmas;

    let trigger = Packet { src: candidate, dst: host.id, msg: Message::RectifyTrigger { trigger_id: 1 } };
    let request = Packet {
        src: host.id,
        dst: predecessor.id,
        msg: Message::RectifyRequest { request_id: host.next_request_id, candidate },
    };
    let waiting = HostState {
        pending_request: Some((request.dst, request.msg)),
        next_request_id: host.next_request_id + 1,
        handled_rectify_triggers: host.handled_rectify_triggers.insert((candidate, 1)),
        ..host
    };
    let response = Packet {
        src: predecessor.id,
        dst: host.id,
        msg: Message::RectifyResponse { request_id: host.next_request_id, candidate },
    };
    let predecessor_id = if between(predecessor.id, candidate, host.id) {
        candidate
    } else {
        host.predecessor
    };
    let next = HostState { predecessor: predecessor_id, pending_request: None, ..waiting };
    assert(waiting.step_with_action(
        &host, Map::empty(), HostAction::HandlePacket { packet: trigger }, Some(request),
    ));
    assert(predecessor.step_with_action(
        &predecessor, Map::empty(), HostAction::HandlePacket { packet: request }, Some(response),
    ));
    assert(next.step_with_action(&waiting, Map::empty(), HostAction::HandlePacket { packet: response }, None));
    let hosts = Map::empty().insert(predecessor.id, predecessor);
    assert(waiting.handle_timeout(hosts).is_none());
    let dead = HostState { is_live: false, ..predecessor };
    let hosts = hosts.insert(predecessor.id, dead);
    let timed_out = HostState { predecessor: candidate, pending_request: None, ..waiting };
    assert(waiting.handle_timeout(hosts) == Some((timed_out, None)));
    assert(timed_out.step_with_action(&waiting, hosts, HostAction::Timeout, None));
    let old_position = predecessor.id.value;
    let candidate_position = candidate.value;
    let host_position = host.id.value;
    if old_position >= host_position
        && (candidate_position > old_position || candidate_position < host_position)
    {
        assert(next.predecessor == candidate);
    }
    if candidate_position == old_position || candidate_position == host_position {
        assert(next.predecessor == host.predecessor);
    }
    assert(!next.step(&next, Map::empty(), Some(response), None));
    let discard = HostAction::DiscardStaleReply { packet: response };
    assert(next.step_with_action(&next, Map::empty(), discard, None));
    assert(!waiting.step_with_action(&waiting, Map::empty(), discard, None));
    assert(!host.step_with_action(
        &host, Map::empty(), HostAction::DiscardStaleReply { packet: trigger }, None,
    ));
    assert(!host.step(&host, Map::empty(), Some(trigger), None));
    assert(!predecessor.step(&predecessor, Map::empty(), Some(request), None));
    let discard = HostAction::DiscardDuplicateRectifyTrigger { packet: trigger };
    assert(!host.step_with_action(&host, Map::empty(), discard, None));
    assert(waiting.step_with_action(&waiting, Map::empty(), discard, None));
    assert(next.step_with_action(&next, Map::empty(), discard, None));
    assert(next.rectification_request(candidate, host.id, 1).is_none());
    assert(next.rectification_request(candidate, host.id, 0).is_some());
}

}
