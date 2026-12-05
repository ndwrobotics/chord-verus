//! Serialized rounds with membership changes between scheduler calls.

use super::{Runner, BOOTSTRAP_SIZE, HostID};
use crate::implementation::driver::Driver;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::{hosts::HostAction, implementation::driver::serial::TURN_BUDGET, system::{FiniteExecution, SystemAction}};

verus! {

#[derive(Clone, Copy)]
pub(crate) enum MembershipEvent {
    Register { id: HostID },
    Join { id: HostID, contact: HostID },
    Fail { id: HostID },
}

impl MembershipEvent {
    pub(crate) open spec fn label(self) -> SystemAction {
        match self {
            Self::Register { id } => SystemAction::Register { id },
            Self::Join { id, contact } => SystemAction::Host {
                id, action: HostAction::Join { contact }, sent: None, received_from: None,
            },
            Self::Fail { id } => SystemAction::Host {
                id, action: HostAction::Fail, sent: None, received_from: None,
            },
        }
    }
}

/// A round snapshots the registered keys and visits each live member once.
/// Membership calls run only between rounds and never leave a query pending.
pub(crate) struct MembershipRunner {
    driver: Driver,
}

impl MembershipRunner {
    pub(crate) closed spec fn execution(&self) -> FiniteExecution {
        self.driver.execution()
    }

    pub(crate) closed spec fn ready(&self) -> bool {
        let trace = self.execution();
        self.driver.valid_provenance() && self.driver.model().maintenance_safe() && self.driver.idle()
            && trace.is_valid() && trace.states.last() == self.driver.model()
            && trace.serves_live_sends(0, trace.actions.len())
    }

    pub(crate) closed spec fn round_capacity(&self) -> bool {
        self.driver.counter_capacity((self.driver.registered_count() * TURN_BUDGET) as nat)
    }

    pub(crate) fn new(predecessors: [HostID; BOOTSTRAP_SIZE]) -> (runner: Self)
        requires forall |i: int| 0 <= i < BOOTSTRAP_SIZE ==> (#[trigger] predecessors@[i]).well_formed(),
        ensures runner.ready(), runner.execution().actions.len() == 0,
    {
        let bootstrap = Runner::with_predecessors(predecessors);
        let runner = Self { driver: bootstrap.driver };
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert(runner.driver.execution().states == seq![runner.driver.model()]);
            assert(runner.driver.execution().is_valid());
            runner.driver.model().initial_maintenance_is_safe();
            runner.driver.initially_idle();
        }
        runner
    }

    /// Rejected requests leave the state and recorded actions unchanged.
    pub(crate) fn change_membership(&mut self, event: MembershipEvent) -> (applied: bool)
        requires old(self).ready(),
        ensures
            final(self).ready(),
            if applied {
                final(self).execution().actions == old(self).execution().actions.push(event.label())
                    && final(self).execution().states.take(old(self).execution().states.len() as int)
                        == old(self).execution().states
            } else { final(self).execution() == old(self).execution() },
    {
        let ghost before = self.driver;
        let applied = match event {
            MembershipEvent::Register { id } => self.driver.register(id),
            MembershipEvent::Join { id, contact } => self.driver.join(id, contact),
            MembershipEvent::Fail { id } => self.driver.fail(id),
        };
        proof {
            let label = event.label();
            assert(self.driver.records_membership_change(&before, label, applied));
            self.driver.membership_keeps_idle(&before, label, applied);
            if applied {
                if let MembershipEvent::Join { id, .. } = event {
                    use_type_invariant(&id);
                    self.driver.model().join_preserves_maintenance_safety(before.model(), label);
                } else {
                    self.driver.model().maintenance_preserves_safety(before.model());
                }
                self.driver.carry_service(before, self.driver.actions().len());
            }
            assert(self.ready());
        }
        applied
    }

    /// Completes one maintenance round or leaves the runner unchanged if the budget is too small.
    pub(crate) fn run_round(&mut self) -> (completed: bool)
        requires old(self).ready(),
        ensures
            final(self).ready(), completed == old(self).round_capacity(),
            if completed {
                final(self).execution().actions.take(old(self).execution().actions.len() as int)
                    == old(self).execution().actions
                    && final(self).execution().states.take(old(self).execution().states.len() as int)
                        == old(self).execution().states
                    && old(self).execution().actions.len() < final(self).execution().actions.len()
                    && final(self).execution().starts_members_in(
                        old(self).execution().actions.len(), final(self).execution().actions.len(),
                    )
            } else { final(self).execution() == old(self).execution() },
    {
        let ghost start = self.driver;
        let keys = self.driver.registered_keys();
        if !self.driver.can_complete_round(&keys) {
            return false;
        }
        let ghost mut witnesses = Map::<u64, nat>::empty();
        proof { self.driver.extends_own_execution(); }
        let mut index = 0;
        while index < keys.len()
            invariant
                index <= keys@.len(), start == old(self).driver,
                start.execution().is_valid(), start.execution().states.last() == start.model(),
                start.model().maintenance_safe(),
                old(self).round_capacity(),
                self.ready(), self.driver.extends_execution(&start),
                self.driver.model().same_membership(start.model()),
                forall |id: HostID| #[trigger] start.model().host_states.contains_key(id) == keys@.contains(id.value),
                self.driver.counter_capacity(((keys@.len() - index) * TURN_BUDGET) as nat),
                forall |i: int| 0 <= i < index && #[trigger] start.model().is_member(HostID { value: keys@[i] }) ==> ({
                    let key = keys@[i];
                    let edge = witnesses.index(key);
                    witnesses.contains_key(key) && start.actions().len() <= edge < self.driver.actions().len()
                        && self.driver.actions()[edge as int].starts_stabilization(HostID { value: key })
                }),
            decreases keys@.len() - index,
        {
            let key = keys[index];
            let id = HostID::new(key);
            if id.value == key && self.driver.is_member_exec(id) {
                let ghost before = self.driver;
                assert(TURN_BUDGET == 14);
                assert(self.driver.counter_capacity(TURN_BUDGET as nat));
                self.driver.serial_turn(id);
                proof {
                    broadcast use vstd::seq::group_seq_axioms;
                    broadcast use vstd::map::group_map_lemmas;
                    let previous = witnesses;
                    witnesses = witnesses.insert(key, before.actions().len());
                    self.driver.carry_service(before, self.driver.actions().len());
                    self.driver.chain_execution(before, start);
                    self.driver.model().chain_same_membership(before.model(), start.model());
                    assert forall |i: int| 0 <= i <= index
                        && #[trigger] start.model().is_member(HostID { value: keys@[i] }) implies ({
                        let key = keys@[i];
                        let edge = witnesses.index(key);
                        witnesses.contains_key(key) && start.actions().len() <= edge < self.driver.actions().len()
                            && self.driver.actions()[edge as int].starts_stabilization(HostID { value: key })
                    }) by {
                        if keys@[i] != key {
                            let edge = previous.index(keys@[i]);
                            assert(self.driver.actions()[edge as int] == before.actions()[edge as int]);
                        }
                    };
                    assert forall |peer: HostID| #[trigger] self.driver.model().is_member(peer) implies
                        self.driver.model().host_states.index(peer).next_request_id
                            + (keys@.len() - index - 1) * TURN_BUDGET <= u64::MAX by {
                        assert(before.model().is_member(peer));
                    };
                }
            } else {
                proof {
                    let raw = HostID { value: key };
                    if start.model().is_member(raw) {
                        start.model().maintenance_member(raw);
                        HostID::from_in_range(raw.value);
                        assert(self.driver.model().is_member(raw));
                        assert(false);
                    }
                }
            }
            index += 1;
        }
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            let trace = self.execution();
            let begin = start.actions().len();
            assert(start.execution().states[begin as int] == start.model());
            assert(trace.states[begin as int] == start.model());
            assert forall |id: HostID| #[trigger] trace.states[begin as int].is_member(id) implies
                exists |edge: int| begin <= edge < trace.actions.len()
                    && #[trigger] trace.actions[edge].starts_stabilization(id) by {
                assert(start.model().host_states.contains_key(id));
                let i = keys@.lemma_contains_to_index(id.value);
                assert(start.model().is_member(HostID { value: keys@[i] }));
                let edge = witnesses.index(id.value);
                assert(trace.actions[edge as int].starts_stabilization(id));
            };
            let member = start.model().maintenance_has_member();
            assert(exists |edge: int| begin <= edge < trace.actions.len()
                && #[trigger] trace.actions[edge].starts_stabilization(member));
        }
        true
    }
}

}

#[cfg(test)]
mod tests {
    use super::{HostID, MembershipEvent, MembershipRunner};

    #[test]
    fn join_failure_and_rejoin_preserve_maintenance() {
        let [a, b, c, d, joining] = [0, 1, 2, 3, 7].map(HostID::new);
        let mut runner = MembershipRunner::new([d, a, b, c]);

        assert!(!runner.change_membership(MembershipEvent::Fail { id: a }));
        assert!(!runner.change_membership(MembershipEvent::Join { id: joining, contact: d }));
        assert!(runner.change_membership(MembershipEvent::Register { id: joining }));
        assert!(!runner.change_membership(MembershipEvent::Register { id: joining }));
        assert!(!runner.change_membership(MembershipEvent::Join { id: joining, contact: b }));
        assert!(runner.change_membership(MembershipEvent::Join { id: joining, contact: d }));
        // Existing lists can still skip 7. Four registered survivors alone are insufficient.
        assert!(!runner.change_membership(MembershipEvent::Fail { id: a }));

        for _ in 0..4 {
            assert!(runner.run_round());
        }
        let before = runner.driver.host(a).unwrap().next_request_id;
        assert!(before > 0);
        assert!(runner.change_membership(MembershipEvent::Fail { id: a }));
        let failed = runner.driver.host(a).unwrap();
        assert!(!failed.is_live);
        assert_eq!(failed.next_request_id, before);
        assert!(failed.pending_request.is_none());

        for _ in 0..4 {
            assert!(runner.run_round());
        }
        assert!(runner.change_membership(MembershipEvent::Join { id: a, contact: joining }));
        assert_eq!(runner.driver.host(a).unwrap().next_request_id, before);
        for _ in 0..4 {
            assert!(runner.run_round());
        }

        for (id, neighbor) in [(a, b), (b, c), (c, d), (d, joining), (joining, a)] {
            let host = runner.driver.host(id).unwrap();
            assert!(host.is_live);
            assert_eq!(host.successors[0].value, neighbor.value);
            assert_eq!(runner.driver.host(neighbor).unwrap().predecessor.value, id.value);
            assert!(host.pending_request.is_none());
        }
    }
}
