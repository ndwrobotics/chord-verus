//! Proof helpers shared across the Chord model.

use vstd::prelude::*;

verus! {

/// Proves `p(n)` from the base case and the successor step.
pub(crate) proof fn nat_induction(n: nat, p: spec_fn(nat) -> bool)
    requires
        p(0),
        forall |k: nat| p(k) ==> #[trigger] p(k + 1),
    ensures
        p(n),
    decreases n,
{
    if n > 0 {
        let prev = (n - 1) as nat;
        nat_induction(prev, p);
        assert(p(prev + 1));
    }
}

}
