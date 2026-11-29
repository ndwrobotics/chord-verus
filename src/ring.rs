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

/// Tests whether three distinct positions occur in the given clockwise order.
pub open(crate) spec fn between(p1: RingPosition, p2: RingPosition, p3: RingPosition) -> (out: bool)
{
    p1.value < p2.value < p3.value
        || p2.value < p3.value < p1.value
        || p3.value < p1.value < p2.value
}

}
