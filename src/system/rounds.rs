//! Finite prefixes with variable-length maintenance rounds.

use super::FiniteExecution;
#[cfg(verus_keep_ghost)]
use crate::ring::HostID;
use vstd::prelude::*;

verus! {

pub(crate) ghost struct CompletedRounds {
    pub trace: FiniteExecution,
    /// Action offsets. Each round is the half-open interval between adjacent offsets.
    pub boundaries: Seq<nat>,
}

impl FiniteExecution {
    /// On a fixed-membership trace, sends to live recipients are dispatched on
    /// the next edge. Sends to absent recipients have no abstract dispatch.
    pub(crate) open spec fn dispatches_live_sends_from(self, start: nat) -> bool {
        forall |edge: int| start <= edge < self.actions.len()
            && #[trigger] self.actions[edge].sent_packet().is_some()
            && self.states[0].is_member(self.actions[edge].sent_packet().unwrap().dst)
            ==> edge + 1 < self.actions.len() && self.actions[edge + 1].dispatches_send(edge as nat)
    }
}

impl CompletedRounds {
    pub(crate) open spec fn starts_in_round(self, round: nat, id: HostID) -> bool {
        exists |edge: int| self.boundaries[round as int] <= edge < self.boundaries[round as int + 1]
            && #[trigger] self.trace.actions[edge].starts_stabilization(id)
    }

    pub(crate) open spec fn certifies(self, rounds: nat) -> bool {
        self.trace.is_valid() && self.trace.membership_is_stable()
            && self.trace.dispatches_live_sends_from(0)
            && self.boundaries.len() == rounds + 1 && self.boundaries[0] == 0
            && self.boundaries[rounds as int] == self.trace.actions.len()
            && (forall |r: int| 0 <= r <= rounds ==>
                r <= #[trigger] self.boundaries[r] <= self.trace.actions.len())
            && (forall |r: int| 0 <= r < rounds ==>
                self.boundaries[r] < #[trigger] self.boundaries[r + 1])
            && (forall |r: nat, id: HostID| r < rounds && self.trace.states[0].is_member(id)
                ==> #[trigger] self.starts_in_round(r, id))
    }

    pub(crate) proof fn append_round(self, trace: FiniteExecution, rounds: nat) -> (extended: Self)
        requires
            self.certifies(rounds),
            trace.is_valid(), trace.membership_is_stable(),
            trace.states.take(self.trace.states.len() as int) == self.trace.states,
            trace.actions.take(self.trace.actions.len() as int) == self.trace.actions,
            self.trace.actions.len() < trace.actions.len(),
            trace.dispatches_live_sends_from(self.trace.actions.len()),
            forall |id: HostID| #[trigger] trace.states[0].is_member(id) ==>
                exists |edge: int| self.trace.actions.len() <= edge < trace.actions.len()
                    && #[trigger] trace.actions[edge].starts_stabilization(id),
        ensures extended.certifies(rounds + 1), extended.trace == trace,
    {
        broadcast use vstd::seq::group_seq_axioms;
        let end = self.trace.actions.len();
        let extended = Self { trace, boundaries: self.boundaries.push(trace.actions.len()) };
        assert(trace.states[0] == self.trace.states[0]);
        assert forall |edge: int| 0 <= edge < trace.actions.len()
            && #[trigger] trace.actions[edge].sent_packet().is_some()
            && trace.states[0].is_member(trace.actions[edge].sent_packet().unwrap().dst) implies
                edge + 1 < trace.actions.len() && trace.actions[edge + 1].dispatches_send(edge as nat) by {
            if edge < end {
                assert(trace.actions[edge] == self.trace.actions[edge]);
                assert(edge + 1 < end);
                assert(trace.actions[edge + 1] == self.trace.actions[edge + 1]);
            }
        };
        assert forall |r: int| 0 <= r <= rounds + 1 implies
            r <= #[trigger] extended.boundaries[r] <= trace.actions.len() by {
            if r <= rounds {
                assert(extended.boundaries[r] == self.boundaries[r]);
            } else {
                assert(rounds <= self.boundaries[rounds as int]);
            }
        };
        assert forall |r: int| 0 <= r < rounds + 1 implies
            extended.boundaries[r] < #[trigger] extended.boundaries[r + 1] by {
            assert(extended.boundaries[r] == self.boundaries[r]);
            if r < rounds {
                assert(extended.boundaries[r + 1] == self.boundaries[r + 1]);
            }
        };
        assert forall |r: nat, id: HostID| r < rounds + 1 && trace.states[0].is_member(id)
            implies #[trigger] extended.starts_in_round(r, id) by {
            let edge = if r < rounds {
                assert(self.starts_in_round(r, id));
                let edge = choose |edge: int| self.boundaries[r as int] <= edge < self.boundaries[r as int + 1]
                    && #[trigger] self.trace.actions[edge].starts_stabilization(id);
                assert(0 <= (r as int) < r as int + 1 <= rounds);
                assert(0 <= edge < end);
                assert(trace.actions[edge] == self.trace.actions[edge]);
                edge
            } else {
                choose |edge: int| end <= edge < trace.actions.len() && #[trigger] trace.actions[edge].starts_stabilization(id)
            };
            assert(extended.boundaries[r as int] <= edge < extended.boundaries[r as int + 1]);
            assert(extended.trace.actions[edge].starts_stabilization(id));
            assert(exists |at: int|
                extended.boundaries[r as int] <= at < extended.boundaries[r as int + 1]
                    && #[trigger] extended.trace.actions[at].starts_stabilization(id));
        };
        extended
    }
}

} // verus!
