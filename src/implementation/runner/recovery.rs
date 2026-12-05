//! Checks recovery and bounded progress over actual runner events.

use super::{Event, Outcome, Runner, BOOTSTRAP_SIZE};
use crate::{hosts::R, ring::HostID, system::FiniteExecution};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use {
    super::membership::MembershipRunner,
    crate::system::SystemAction,
};

verus! {

pub(crate) const TURN_STEPS: usize = 6;
pub(crate) const ROUND_STEPS: usize = TURN_STEPS * BOOTSTRAP_SIZE;

// Verify the recovery call using only the membership runner's public contracts.
#[cfg(verus_keep_ghost)]
fn recover_membership_bootstrap(predecessors: [HostID; BOOTSTRAP_SIZE]) -> (runner: MembershipRunner)
    requires forall |i: int| 0 <= i < BOOTSTRAP_SIZE ==> (#[trigger] predecessors@[i]).well_formed(),
    ensures runner.execution().states.last().is_ideal(),
{
    let mut runner = MembershipRunner::new(predecessors);
    runner.run_until_ideal(41);
    runner
}

spec fn scheduled(action: SystemAction, edge: nat) -> bool {
    let phase = edge % (TURN_STEPS as nat);
    (if phase == 0 {
        action.starts_stabilization(HostID {
            value: ((edge / (TURN_STEPS as nat)) % (BOOTSTRAP_SIZE as nat)) as u64,
        })
    } else {
        action.dispatches_send((edge - 1) as nat)
    }) && action.sent_packet().is_some() == (phase < TURN_STEPS - 1)
}

proof fn completed_rounds_supply_progress(trace: FiniteExecution, rounds: nat)
    requires
        trace.states.len() > 0,
        trace.actions.len() == rounds * ROUND_STEPS,
        Runner::has_bootstrap_members(trace.states[0]),
        forall |edge: nat| edge < trace.actions.len() ==> #[trigger] scheduled(trace.actions[edge as int], edge),
    ensures
        trace.all_sends_dispatched(),
        trace.every_member_starts_each_round(rounds, ROUND_STEPS as nat),
{
    use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;

    assert(ROUND_STEPS == 24 && BOOTSTRAP_SIZE == 4 && TURN_STEPS == 6);
    assert forall |sent: int| 0 <= sent < trace.actions.len()
        && #[trigger] trace.actions[sent].sent_packet().is_some() implies
        exists |at: int| sent < at < trace.actions.len()
            && #[trigger] trace.actions[at].dispatches_send(sent as nat) by {
        assert(scheduled(trace.actions[sent], sent as nat));
        assert(sent % (TURN_STEPS as int) < TURN_STEPS - 1);
        let at = sent + 1;
        lemma_fundamental_div_mod_converse(
            at, TURN_STEPS as int, sent / (TURN_STEPS as int), sent % (TURN_STEPS as int) + 1,
        );
        assert(at < trace.actions.len()) by {
            if at == trace.actions.len() {
                assert(at == (rounds as int * 4) * 6);
                lemma_fundamental_div_mod_converse(at, 6, rounds as int * 4, 0);
            }
        };
        assert(scheduled(trace.actions[at], at as nat));
    };
    assert forall |round: nat, id: HostID| round < rounds && trace.states[0].is_member(id)
        implies #[trigger] trace.starts_in_round(id, round, ROUND_STEPS as nat) by {
        assert(id.value < BOOTSTRAP_SIZE);
        let turn = round as int * 4 + id.value as int;
        let edge = turn * 6;
        lemma_fundamental_div_mod_converse(edge, TURN_STEPS as int, turn, 0);
        lemma_fundamental_div_mod_converse(turn, BOOTSTRAP_SIZE as int, round as int, id.value as int);
        assert(round * ROUND_STEPS <= edge < (round + 1) * ROUND_STEPS);
        assert(0 <= edge < trace.actions.len());
        assert(scheduled(trace.actions[edge], edge as nat));
    };
}

impl Runner {
    fn check_neighbors(&self, id: HostID, successors: [HostID; R], predecessor: HostID) -> (matches: bool)
        ensures matches ==> self.model().host_states.contains_key(id)
            && self.model().host_states.index(id).successors() == successors@
            && self.model().host_states.index(id).predecessor() == predecessor,
    {
        let host = match self.driver.host(id) {
            Some(host) => host,
            None => return false,
        };
        let matches = host.predecessor.value == predecessor.value
            && host.successors[0].value == successors[0].value
            && host.successors[1].value == successors[1].value
            && host.successors[2].value == successors[2].value;
        assert(matches ==> host.successors@ =~= successors@);
        matches
    }

    fn check_ideal_bootstrap_ring(&self) -> (ideal: bool)
        requires Self::has_bootstrap_members(self.model()),
        ensures ideal ==> self.model().is_ideal(),
    {
        let a = HostID::new(0);
        let b = HostID::new(1);
        let c = HostID::new(2);
        let d = HostID::new(3);
        if !self.check_neighbors(a, [b, c, d], d)
            || !self.check_neighbors(b, [c, d, a], a)
            || !self.check_neighbors(c, [d, a, b], b)
            || !self.check_neighbors(d, [a, b, c], c)
        {
            return false;
        }
        proof {
            broadcast use vstd::seq::group_seq_axioms;
            assert((1u64 << crate::ring::M) == 0x8000_0000_0000_0000u64) by (bit_vector);
            HostID::from_in_range(0);
            HostID::from_in_range(1);
            HostID::from_in_range(2);
            HostID::from_in_range(3);
            self.model().four_node_ring_is_ideal(a, b, c, d);
        }
        true
    }

    /// Runs the fixed repair scenario and certifies the observed finite trace.
    /// Each complete turn starts stabilization, then handles five consecutive sends.
    /// At least two rounds include recovery and another full pass over the ring.
    pub(crate) fn demonstrate_recovery(rounds: usize) -> (result: Option<Ghost<FiniteExecution>>)
        ensures
            match result {
                Some(trace) => {
                    let trace = trace@;
                    rounds >= 2
                        && trace.actions.len() == rounds * ROUND_STEPS
                        && trace.is_valid()
                        && trace.membership_is_stable()
                        && !trace.states[0].is_ideal()
                        && (forall |t: int| TURN_STEPS <= t < trace.states.len() ==>
                            #[trigger] trace.states[t].is_ideal())
                        && trace.all_sends_dispatched()
                        && trace.every_member_starts_each_round(rounds as nat, ROUND_STEPS as nat)
                },
                None => true,
            },
    {
        if rounds < 2 {
            return None;
        }
        let steps = match rounds.checked_mul(ROUND_STEPS) {
            Some(steps) => steps,
            None => return None,
        };
        let mut runner = Self::bootstrap(true);
        let ghost initial = runner.model();
        let ghost mut trace = FiniteExecution { states: seq![initial], actions: Seq::empty() };
        let mut previous_send = None::<usize>;
        let mut edge = 0;
        while edge < steps
            invariant
                runner.valid(),
                rounds >= 2,
                steps == rounds * ROUND_STEPS,
                edge <= steps,
                trace.is_valid(), trace.membership_is_stable(),
                trace.states[0] == initial, !initial.is_ideal(), Self::has_bootstrap_members(initial),
                trace.states.last() == runner.model(),
                trace.actions == runner.actions(), trace.actions.len() == edge,
                edge % TURN_STEPS != 0 ==> (previous_send matches Some(index)
                    && runner.driver.send_origins()[index as int] == edge - 1),
                forall |t: int| TURN_STEPS <= t < trace.states.len() ==> #[trigger] trace.states[t].is_ideal(),
                forall |t: nat| t < edge ==> #[trigger] scheduled(trace.actions[t as int], t),
            decreases steps - edge,
        {
            let phase = edge % TURN_STEPS;
            let ghost origins = runner.driver.send_origins();
            let (id, event, outcome) = runner.step_recorded(Ghost(0nat));
            let ghost action = runner.actions()[edge as int];
            if phase == 0 {
                if !matches!(event, Event::Stabilize) || id.value != ((edge / TURN_STEPS) % BOOTSTRAP_SIZE) as u64 {
                    return None;
                }
            } else if !matches!(event, Event::Deliver { sent_index } if previous_send == Some(sent_index)) {
                return None;
            }
            let sent = match outcome {
                Ok(Outcome::Applied { sent_index }) if sent_index.is_some() == (phase < TURN_STEPS - 1) =>
                    sent_index,
                _ => return None,
            };
            proof {
                broadcast use vstd::seq::group_seq_axioms;
                assert(event.labels(outcome, id, action, origins));
                assert(scheduled(action, edge as nat));
                trace = trace.append(runner.model(), action);
                assert(trace.states[edge + 1] == runner.model());
                assert(runner.model().same_membership(initial));
            }
            if edge + 1 >= TURN_STEPS && !runner.check_ideal_bootstrap_ring() {
                return None;
            }
            proof {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(edge as int, TURN_STEPS as int);
                if sent.is_none() {
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                        edge + 1, TURN_STEPS as int, edge / TURN_STEPS + 1, 0,
                    );
                }
            }
            previous_send = sent;
            edge += 1;
        }
        proof { completed_rounds_supply_progress(trace, rounds as nat); }
        Some(Ghost(trace))
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::Runner;

    #[test]
    fn runner_repairs_and_stays_ideal_for_subsequent_rounds() {
        assert!(Runner::demonstrate_recovery(3).is_some());
    }
}
