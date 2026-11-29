//! Positions and clockwise ordering on the identifier ring.

use vstd::prelude::*;

verus! {

pub const M: u64 = 63; // Bit length of ring positions

/// A node identifier or reference on the ring, including references to failed nodes.
pub struct HostID {
    pub(crate) value: u64,
}

impl HostID {
    #[verifier::type_invariant]
    pub(crate) open spec fn well_formed(self) -> bool {
        self.value < (1u64 << M)
    }

    pub closed spec fn from_raw(value: u64) -> Self {
        Self { value: (value % (1u64 << M)) as u64 }
    }

    pub(crate) open spec fn clockwise_next(self) -> Self {
        Self { value: ((self.value as int + 1) % ((1u64 << M) as int)) as u64 }
    }

    pub fn new(value: u64) -> (out: Self)
        ensures out == Self::from_raw(value),
    {
        assert((1u64 << M) > 0) by (bit_vector);
        Self { value: value % (1u64 << M) }
    }
}

/// Tests whether `candidate` is strictly inside the clockwise arc from `start` to `end`.
/// Equal endpoints make a full turn containing every other position.
pub open(crate) spec fn between(
    start: HostID,
    candidate: HostID,
    end: HostID,
) -> bool
{
    if start.value < end.value {
        start.value < candidate.value < end.value
    } else {
        start.value < candidate.value || candidate.value < end.value
    }
}

}
