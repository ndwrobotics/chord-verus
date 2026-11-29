//! Ideal ring states and the eventual convergence claim.

use super::{SpecExecution, SpecState};
use crate::{
    hosts::{HostID, HostState, R},
    ring::between,
};
use vstd::prelude::*;

verus! {

impl SpecState {
    pub closed spec fn is_ideal(self) -> bool {
        forall |member: HostID| self.is_member(member) ==> {
            let host: HostState = self.host_states.index(member);
            let successors = host.successors();
            let first_successor_id: HostID = successors[0];
            let predecessor_id: HostID = host.predecessor();
            successors.len() == R
                && self.is_member(first_successor_id)
                && self.is_member(predecessor_id)
                && (forall |s: HostID| #[trigger] successors.contains(s) ==> self.is_member(s))
                && (forall |p: HostID| self.is_member(p) ==> {
                    !(#[trigger] between(member.position(), p.position(), first_successor_id.position()))
                })
                && (forall |p: HostID| self.is_member(p) ==> {
                    !(#[trigger] between(predecessor_id.position(), p.position(), member.position()))
                })
                && successors[1..] == self.host_states.index(first_successor_id).successors()[..R - 1]
        }
    }
}

impl SpecExecution {
    spec fn is_join(self, t: nat) -> bool {
        let before = (self.trace)(t);
        let after = (self.trace)(t + 1);
        exists |id: HostID| !before.is_member(id) && #[trigger] after.is_member(id)
    }

    spec fn is_fail(self, t: nat) -> bool {
        let before = (self.trace)(t);
        let after = (self.trace)(t + 1);
        exists |id: HostID| #[trigger] before.is_member(id) && !after.is_member(id)
    }

    spec fn membership_stable_from(self, start: nat) -> bool {
        forall |t: nat| start <= t ==> !#[trigger] self.is_join(t) && !self.is_fail(t)
    }

    spec fn ideal_from(self, start: nat) -> bool {
        forall |t: nat| start <= t ==> #[trigger] (self.trace)(t).is_ideal()
    }
}

/// States the convergence goal. ASSUMPTIONS.md describes the progress premise still needed.
pub closed spec fn eventually_ideal() -> bool {
    forall |spec_execution: SpecExecution, k: nat| {
        spec_execution.is_valid() && #[trigger] spec_execution.membership_stable_from(k)
            ==> exists |t: nat| #[trigger] spec_execution.ideal_from(t)
    }
}

}
