//! Positions and clockwise ordering on the identifier ring.

use vstd::prelude::*;

verus! {

pub const M: u64 = 63; // Bit length of ring positions

pub struct RingPosition {
    pub(crate) value: u64,
}

impl RingPosition {
    #[verifier::type_invariant]
    pub(crate) closed spec fn well_formed(self) -> bool {
        self.value < (1u64 << M)
    }

    pub fn new(value: u64) -> (out: Self)
    {
        assert((1u64 << M) > 0) by (bit_vector);
        Self { value: value % (1u64 << M) }
    }
}

/// Tests whether `candidate` is strictly inside the clockwise arc from `start` to `end`.
/// Equal endpoints make a full turn containing every other position.
pub open(crate) spec fn between(
    start: RingPosition,
    candidate: RingPosition,
    end: RingPosition,
) -> bool
{
    if start.value < end.value {
        start.value < candidate.value < end.value
    } else {
        start.value < candidate.value || candidate.value < end.value
    }
}

}
