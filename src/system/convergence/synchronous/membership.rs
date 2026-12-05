//! Once membership losses cease, the finite identifier space bounds future joins.

use super::{synchronous_protocol_convergence, SpecExecution, SynchronousBounds};
use crate::ring::{HostID, M};
use vstd::prelude::*;

verus! {

impl SpecExecution {
    spec fn live_members_at(self, at: nat) -> Set<HostID> {
        self.trace(at).host_states.dom().filter(|id: HostID| self.trace(at).is_member(id))
    }

    spec fn no_membership_loss_from(self, start: nat) -> bool {
        forall |at: nat| start <= at ==> !#[trigger] self.is_fail(at)
    }

    proof fn live_member_count_is_bounded(self, at: nat)
        requires self.is_valid(),
        ensures self.live_members_at(at).len() <= (1u64 << M) as nat,
    {
        broadcast use vstd::seq::group_seq_axioms;
        broadcast use vstd::set::lemma_set_filter;

        let positions = Seq::new((1u64 << M) as nat, |i: int| HostID::from_raw(i as u64));
        assert forall |id: HostID| #[trigger] self.live_members_at(at).contains(id)
            implies positions.to_set().contains(id) by {
            self.registered_id_is_well_formed(id, at);
            HostID::from_in_range(id.value);
            assert(positions[id.value as int] == id);
        };
        vstd::set_lib::lemma_len_subset(self.live_members_at(at), positions.to_set());
        positions.lemma_cardinality_of_set();
    }

    proof fn live_members_only_grow(self, start: nat, end: nat)
        requires start <= end, self.no_membership_loss_from(start),
        ensures self.live_members_at(start).subset_of(self.live_members_at(end)),
        decreases end - start,
    {
        broadcast use vstd::set::lemma_set_filter;

        if start < end {
            let prev = (end - 1) as nat;
            self.live_members_only_grow(start, prev);
            assert(!self.is_fail(prev));
            assert forall |id: HostID| #[trigger] self.live_members_at(start).contains(id)
                implies self.live_members_at(end).contains(id) by {
                assert(self.trace(prev).is_member(id));
                if !self.trace(end).is_member(id) {
                    assert(self.is_fail(prev));
                }
            };
        }
    }

    proof fn eventually_membership_stable(self, start: nat) -> (stable_from: nat)
        requires self.is_valid(), self.no_membership_loss_from(start),
        ensures start <= stable_from, self.membership_stable_from(stable_from),
        decreases (1u64 << M) as int - self.live_members_at(start).len(),
    {
        broadcast use vstd::set::lemma_set_filter;

        if self.membership_stable_from(start) {
            start
        } else {
            let at = choose |at: nat| start <= at && #[trigger] self.is_join(at);
            let joined = choose |id: HostID| !self.trace(at).is_member(id)
                && #[trigger] self.trace(at + 1).is_member(id);
            self.live_members_only_grow(start, at);
            self.live_members_only_grow(start, at + 1);
            let old = self.live_members_at(start);
            let new = self.live_members_at(at + 1);
            assert(!old.contains(joined) && new.contains(joined));
            old.lemma_subset_not_in_lt(new, joined);
            self.live_member_count_is_bounded(at + 1);
            assert(self.no_membership_loss_from(at + 1));
            self.eventually_membership_stable(at + 1)
        }
    }
}

/// Even if more joins occur after the last membership loss, the ring eventually
/// stays ideal under the synchronous scheduling assumptions.
proof fn synchronous_protocol_convergence_after_losses_stop(
    execution: SpecExecution, bounds: SynchronousBounds, no_losses_from: nat,
)
    requires
        execution.is_valid(),
        execution.follows_synchronous_schedule(bounds),
        execution.no_membership_loss_from(no_losses_from),
    ensures execution.eventually_ideal(),
{
    let stable_from = execution.eventually_membership_stable(no_losses_from);
    synchronous_protocol_convergence(execution, bounds, stable_from);
}

}
