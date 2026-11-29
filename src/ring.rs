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

/// Linear order starting at `cut` and continuing clockwise. Use the full
/// `u64` range so the order also applies to unconstrained spec values.
pub(crate) open spec fn clockwise_rank(cut: HostID, id: HostID) -> int {
    let difference = id.value as int - cut.value as int;
    if difference >= 0 { difference } else { difference + 0x1_0000_0000_0000_0000 }
}

pub(crate) proof fn clockwise_order(cut: HostID, start: HostID, middle: HostID, end: HostID)
    ensures
        between(start, middle, end) == {
            let a = clockwise_rank(cut, start);
            let b = clockwise_rank(cut, middle);
            let c = clockwise_rank(cut, end);
            if a < c { a < b < c } else { a < b || b < c }
        },
{
}

pub(crate) proof fn unskipped_arc_advances(cut: HostID, start: HostID, end: HostID)
    requires
        end != cut,
        !between(start, cut, end),
    ensures
        clockwise_rank(cut, start) < clockwise_rank(cut, end),
{
    clockwise_order(cut, start, cut, end);
}

pub(crate) proof fn consecutive_positions_skip_none(start: HostID, candidate: HostID)
    requires
        start.well_formed(),
        candidate.well_formed(),
    ensures
        start.clockwise_next().well_formed(),
        !between(start, candidate, start.clockwise_next()),
{
    assert((1u64 << M) == 0x8000_0000_0000_0000u64) by (bit_vector);
    let modulus = (1u64 << M) as int;
    if start.value as int + 1 == modulus {
        vstd::arithmetic::div_mod::lemma_mod_self_0(modulus);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod(start.value as nat + 1, modulus as nat);
    }
}

}
