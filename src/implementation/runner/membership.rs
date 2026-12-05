//! Serialized rounds with membership changes between scheduler calls.

use super::{Runner, BOOTSTRAP_SIZE, HostID};
use crate::{implementation::driver::Driver, system::MaintenanceRounds};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::{
    hosts::HostAction,
    implementation::driver::serial::TURN_BUDGET,
    system::{repair_round_bound, FiniteExecution, SystemAction},
};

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
            && trace.serial_dispatches(0, trace.actions.len())
    }

    /// Certifies a reply receipt at any recorded edge, including before membership changes.
    pub(crate) proof fn stabilization_reply_is_current_at(&self, edge: nat)
        requires self.ready(), edge < self.execution().actions.len(),
        ensures self.execution().stabilization_reply_is_current_at(edge),
    {
        self.execution().serial_stabilization_reply_is_current_at(edge);
    }

    pub(crate) closed spec fn round_capacity(&self) -> bool {
        self.driver.counter_capacity((self.driver.registered_count() * TURN_BUDGET) as nat)
    }

    pub(crate) open spec fn round_cost(&self) -> nat {
        (self.execution().states.last().host_states.dom().len() * TURN_BUDGET) as nat
    }

    pub(crate) open spec fn minimum_recovery_rounds(&self) -> nat {
        repair_round_bound(self.execution().states.last().host_states.dom().len())
    }

    /// Counter headroom and an indexable storage budget for the entire run.
    /// The caller supplies storage for the packet history and trigger tables.
    pub(crate) open spec fn recovery_capacity(&self, rounds: nat) -> bool {
        let state = self.execution().states.last();
        let budget = (rounds * self.round_cost()) as nat;
        self.execution().actions.len() + budget <= isize::MAX
            && (forall |id: HostID| #[trigger] state.is_member(id) ==>
                state.host_states.index(id).next_request_id + budget <= u64::MAX)
    }

    pub(crate) fn new(predecessors: [HostID; BOOTSTRAP_SIZE]) -> (runner: Self)
        requires forall |i: int| 0 <= i < BOOTSTRAP_SIZE ==> (#[trigger] predecessors@[i]).well_formed(),
        ensures
            runner.ready(), runner.execution().actions.len() == 0,
            runner.execution().states.last().host_states.dom().len() == BOOTSTRAP_SIZE,
            forall |id: HostID| #[trigger] runner.execution().states.last().is_member(id) ==>
                runner.execution().states.last().host_states.index(id).next_request_id == 0,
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
                let trace = self.execution();
                let prior = before.execution();
                assert(label.received_origin().is_none());
                assert(trace.serial_dispatches(prior.actions.len(), trace.actions.len())) by {
                    broadcast use vstd::seq::group_seq_axioms;
                    assert(trace.actions[prior.actions.len() as int] == label);
                };
                trace.extend_serial_dispatches(prior, 0);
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
            old(self).execution().states.last().is_ideal() ==> final(self).execution().states.last().is_ideal(),
            if completed {
                final(self).execution().actions.take(old(self).execution().actions.len() as int)
                    == old(self).execution().actions
                    && final(self).execution().states.take(old(self).execution().states.len() as int)
                        == old(self).execution().states
                    && old(self).execution().actions.len() < final(self).execution().actions.len()
                    && final(self).execution().starts_members_in(
                        old(self).execution().actions.len(), final(self).execution().actions.len(),
                    )
                    && final(self).execution().stable_between(
                        old(self).execution().actions.len(), final(self).execution().actions.len(),
                    )
                    && final(self).execution().serial_dispatches(
                        old(self).execution().actions.len(), final(self).execution().actions.len(),
                    )
                    && final(self).execution().drains_live_sends(
                        old(self).execution().actions.len(), final(self).execution().actions.len(),
                    )
                    && final(self).round_cost() == old(self).round_cost()
                    && final(self).execution().actions.len()
                        <= old(self).execution().actions.len() + old(self).round_cost()
                    && (forall |id: HostID| #[trigger] final(self).execution().states.last().is_member(id) ==>
                        final(self).execution().states.last().host_states.index(id).next_request_id
                            <= old(self).execution().states.last().host_states.index(id).next_request_id + old(self).round_cost())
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
                self.driver.model().host_states.dom() == start.model().host_states.dom(),
                self.execution().stable_between(start.actions().len(), self.execution().actions.len()),
                self.execution().serial_dispatches(start.actions().len(), self.execution().actions.len()),
                self.execution().actions.len() <= start.actions().len() + index * TURN_BUDGET,
                forall |id: HostID| #[trigger] self.driver.model().is_member(id) ==>
                    self.driver.model().host_states.index(id).next_request_id
                        <= start.model().host_states.index(id).next_request_id + index * TURN_BUDGET,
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
                    let trace = self.execution();
                    let last = before.execution();
                    let from = start.actions().len();
                    let mid = last.actions.len();
                    assert(trace.states[from as int] == last.states[from as int]);
                    assert(last.states[mid as int] == before.model());
                    assert forall |t: int| from <= t <= trace.actions.len() implies
                        #[trigger] trace.states[t].same_membership(trace.states[from as int]) by {
                        if t <= mid {
                            assert(trace.states[t] == last.states[t]);
                        } else {
                            trace.states[t].chain_same_membership(before.model(), trace.states[from as int]);
                        }
                    };
                    trace.extend_serial_dispatches(last, 0);
                    trace.extend_serial_dispatches(last, from);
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
                            + (keys@.len() - index - 1) * TURN_BUDGET <= u64::MAX
                        && self.driver.model().host_states.index(peer).next_request_id
                            <= start.model().host_states.index(peer).next_request_id + (index + 1) * TURN_BUDGET by {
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
            start.registered_count_matches_model();
            self.driver.registered_count_matches_model();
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
            if start.model().is_ideal() {
                trace.ideal_survives_serial_round(begin);
            }
        }
        true
    }

    /// Execute a complete stable suffix from the current round boundary.
    /// The returned ghost certificate records the boundaries and the actual execution.
    pub(crate) fn run_until_ideal(&mut self, rounds: usize) -> (certificate: Ghost<MaintenanceRounds>)
        requires
            old(self).ready(), rounds >= old(self).minimum_recovery_rounds(),
            old(self).recovery_capacity(rounds as nat),
        ensures
            final(self).ready(), final(self).execution().states.last().is_ideal(),
            certificate@.trace == final(self).execution(),
            certificate@.certifies(old(self).execution().actions.len(), rounds as nat),
            certificate@.ideal_from_boundary(old(self).minimum_recovery_rounds(), rounds as nat),
            final(self).execution().actions.take(old(self).execution().actions.len() as int)
                == old(self).execution().actions,
            final(self).execution().states.take(old(self).execution().states.len() as int)
                == old(self).execution().states,
            final(self).execution().actions.len()
                <= old(self).execution().actions.len() + rounds * old(self).round_cost(),
    {
        let ghost initial = self.execution();
        let ghost begin = initial.actions.len();
        let ghost cost = self.round_cost();
        let ghost mut certificate = MaintenanceRounds::initial(initial);
        let mut done = 0;
        while done < rounds
            invariant
                self.ready(), done <= rounds, initial == old(self).execution(),
                begin == initial.actions.len(), cost == self.round_cost(),
                rounds >= old(self).minimum_recovery_rounds(),
                certificate.trace == self.execution(), certificate.certifies(begin, done as nat),
                self.driver.counter_capacity(((rounds - done) * cost) as nat),
                self.execution().actions.len() + (rounds - done) * cost <= isize::MAX,
                begin <= self.execution().actions.len(),
                initial.states.len() <= self.execution().states.len(),
                self.execution().actions.len() <= begin + done * cost,
                self.execution().actions.take(begin as int) == initial.actions,
                self.execution().states.take(initial.states.len() as int) == initial.states,
            decreases rounds - done,
        {
            let ghost prior = self.execution();
            proof {
                assert((rounds - done) * cost >= cost) by (nonlinear_arith)
                    requires done < rounds;
                self.driver.registered_count_matches_model();
                assert(self.round_capacity());
            }
            let _completed = self.run_round();
            assert(_completed);
            proof {
                broadcast use vstd::seq::group_seq_axioms;
                certificate = certificate.extend(self.execution(), begin, done as nat);
                assert(self.execution().actions.take(begin as int) =~= initial.actions);
                assert(self.execution().states.take(prior.states.len() as int) == prior.states);
                assert(prior.states.take(initial.states.len() as int) == initial.states);
                assert(self.execution().states.take(initial.states.len() as int) =~= initial.states) by {
                    assert forall |t: int| 0 <= t < initial.states.len() implies
                        #[trigger] self.execution().states[t] == initial.states[t] by {
                        assert(t < prior.states.len());
                    };
                };
                assert((rounds - done) * cost == (rounds - done - 1) * cost + cost) by (nonlinear_arith);
                assert((done + 1) * cost == done * cost + cost) by (nonlinear_arith);
                assert forall |id: HostID| #[trigger] self.driver.model().is_member(id) implies
                    self.driver.model().host_states.index(id).next_request_id + (rounds - done - 1) * cost <= u64::MAX by {
                    let at = prior.actions.len();
                    assert(self.execution().states[at as int] == prior.states.last());
                    assert(self.execution().states.last().same_membership(prior.states.last()));
                    assert(prior.states.last().is_member(id));
                };
            }
            done += 1;
        }
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert(initial.states[begin as int] == initial.states.last());
            assert(certificate.trace.states[begin as int] == initial.states.last());
            certificate.converges(begin, rounds as nat);
        }
        Ghost(certificate)
    }
}

}

#[cfg(test)]
mod tests {
    use super::{HostID, MembershipEvent, MembershipRunner};

    fn check_ring(runner: &MembershipRunner, ring: &[HostID]) {
        for (index, id) in ring.iter().enumerate() {
            let host = runner.driver.host(*id).unwrap();
            assert!(host.is_live);
            for offset in 1..=crate::hosts::R {
                assert_eq!(host.successors[offset - 1].value, ring[(index + offset) % ring.len()].value);
            }
            assert_eq!(host.predecessor.value, ring[(index + ring.len() - 1) % ring.len()].value);
            assert!(host.pending_request.is_none());
        }
    }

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

        // Five registered keys give a 60-round recovery budget, including when one is dead.
        runner.run_until_ideal(60);
        let ring = [a, b, c, d, joining];
        check_ring(&runner, &ring);
        let before = runner.driver.host(a).unwrap().next_request_id;
        assert!(before > 0);
        assert!(runner.change_membership(MembershipEvent::Fail { id: a }));
        let failed = runner.driver.host(a).unwrap();
        assert!(!failed.is_live);
        assert_eq!(failed.next_request_id, before);
        assert!(failed.pending_request.is_none());

        runner.run_until_ideal(60);
        check_ring(&runner, &ring[1..]);
        assert!(runner.change_membership(MembershipEvent::Join { id: a, contact: joining }));
        assert_eq!(runner.driver.host(a).unwrap().next_request_id, before);
        runner.run_until_ideal(60);

        check_ring(&runner, &ring);
        for _ in 0..2 {
            assert!(runner.run_round());
            check_ring(&runner, &ring);
        }
    }
}
