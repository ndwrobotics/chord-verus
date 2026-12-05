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

/// Completed rounds in a stable suffix of a trace that begins at bootstrap.
pub(crate) ghost struct MaintenanceRounds {
    pub trace: FiniteExecution,
    pub boundaries: Seq<nat>,
}

impl MaintenanceRounds {
    pub(crate) open spec fn ideal_from_boundary(self, first: nat, last: nat) -> bool {
        forall |round: int| first <= round <= last ==>
            #[trigger] self.trace.states[self.boundaries[round] as int].is_ideal()
    }

    pub(crate) open spec fn certifies(self, start: nat, rounds: nat) -> bool {
        let trace = self.trace;
        let end = trace.actions.len();
        trace.is_valid() && trace.stable_between(start, end) && trace.serial_dispatches(start, end)
            && self.boundaries.len() == rounds + 1 && self.boundaries[0] == start
            && self.boundaries[rounds as int] == end
            && (forall |i: int| 0 <= i <= rounds ==> {
                let edge = #[trigger] self.boundaries[i];
                start <= edge <= end && trace.states[edge as int].members_idle()
            })
            && (forall |i: int| 0 <= i < rounds ==> #[trigger] self.covers_round(i))
    }

    pub(crate) open spec fn covers_round(self, i: int) -> bool {
        let from = self.boundaries[i];
        let to = self.boundaries[i + 1];
        from < to && self.trace.starts_members_in(from, to) && self.trace.drains_live_sends(from, to)
    }

    pub(crate) proof fn initial(trace: FiniteExecution) -> (rounds: Self)
        requires trace.is_valid(), trace.states.last().members_idle(),
        ensures rounds.trace == trace, rounds.certifies(trace.actions.len(), 0),
    {
        broadcast use vstd::seq::group_seq_axioms;
        Self { trace, boundaries: seq![trace.actions.len()] }
    }

    pub(crate) proof fn extend(self, trace: FiniteExecution, start: nat, rounds: nat) -> (next: Self)
        requires
            self.certifies(start, rounds), trace.is_valid(),
            trace.actions.take(self.trace.actions.len() as int) == self.trace.actions,
            trace.states.take(self.trace.states.len() as int) == self.trace.states,
            ({
                let from = self.trace.actions.len();
                let to = trace.actions.len();
                from < to && trace.states.last().members_idle()
                    && trace.stable_between(from, to) && trace.serial_dispatches(from, to)
                    && trace.starts_members_in(from, to) && trace.drains_live_sends(from, to)
            }),
        ensures next.trace == trace, next.certifies(start, rounds + 1),
    {
        broadcast use vstd::seq::group_seq_axioms;
        let mid = self.trace.actions.len();
        let end = trace.actions.len();
        let next = Self { trace, boundaries: self.boundaries.push(end) };
        assert(trace.states[start as int] == self.trace.states[start as int]);
        assert(trace.states[mid as int] == self.trace.states[mid as int]);
        assert forall |t: int| start <= t <= end implies
            #[trigger] trace.states[t].same_membership(trace.states[start as int]) by {
            if t <= mid {
                assert(trace.states[t] == self.trace.states[t]);
            } else {
                trace.states[t].chain_same_membership(trace.states[mid as int], trace.states[start as int]);
            }
        };
        assert forall |t: int| start <= t < end implies
            match #[trigger] trace.actions[t].received_origin() {
                Some(origin) => start <= origin && origin + 1 == t,
                None => true,
            } by {
            if t < mid {
                assert(trace.actions[t] == self.trace.actions[t]);
            }
        };
        assert forall |i: int| 0 <= i <= rounds + 1 implies ({
            let edge = #[trigger] next.boundaries[i];
            start <= edge <= end && trace.states[edge as int].members_idle()
        }) by {
            if i <= rounds {
                let edge = self.boundaries[i];
                assert(trace.states[edge as int] == self.trace.states[edge as int]);
            }
        };
        assert forall |i: int| 0 <= i < rounds + 1 implies #[trigger] next.covers_round(i) by {
            if i < rounds {
                assert(self.covers_round(i));
                let from = self.boundaries[i];
                let to = self.boundaries[i + 1];
                assert(trace.states[from as int] == self.trace.states[from as int]);
                assert forall |id: HostID| #[trigger] trace.states[from as int].is_member(id) implies
                    exists |edge: int| from <= edge < to && #[trigger] trace.actions[edge].starts_stabilization(id) by {
                    let edge = choose |edge: int| from <= edge < to
                        && #[trigger] self.trace.actions[edge].starts_stabilization(id);
                    assert(trace.actions[edge] == self.trace.actions[edge]);
                };
                assert forall |edge: int| from <= edge < to
                    && (#[trigger] trace.actions[edge].sent_packet() matches Some(packet)
                        && trace.states[edge + 1].is_member(packet.dst)) implies
                    edge + 1 < to && trace.actions[edge + 1].dispatches_send(edge as nat) by {
                    assert(trace.actions[edge] == self.trace.actions[edge]);
                    assert(trace.states[edge + 1] == self.trace.states[edge + 1]);
                    assert(edge + 1 < to);
                    assert(trace.actions[edge + 1] == self.trace.actions[edge + 1]);
                };
            }
        };
        next
    }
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
