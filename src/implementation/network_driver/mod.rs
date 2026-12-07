//! Executable entry points and the ghost refinement interface for TCP.

pub(super) mod host_steps;
pub(crate) mod local_trace;
#[cfg(verus_keep_ghost)]
mod network;
mod network_driver;
#[cfg(verus_keep_ghost)]
pub(crate) use network_driver::{NetworkAction, NetworkDriver};

use super::network_node::NetworkNode;
use crate::hosts::R;
use std::{io, net::SocketAddr};
use vstd::prelude::*;

verus! {

/// Number of members in the protocol's initial ring.
pub const BOOTSTRAP_NODES: usize = R + 1;

/// Initializes a TCP node with the common bootstrap member table.
pub fn initialize(
    local_id: u64,
    members: [(u64, SocketAddr); BOOTSTRAP_NODES],
) -> (result: io::Result<NetworkNode>)
    ensures result matches Ok(node) ==>
        node.has_verified_state() && node.step_count() == 0 && node.bootstrap_uses(local_id, members),
{
    NetworkNode::bind(local_id, members)
}

/// Runs one iteration of the TCP node's event loop.
pub fn event_loop(node: &mut NetworkNode) -> (result: io::Result<()>)
    requires old(node).has_verified_state(),
    ensures
        final(node).has_verified_state(),
        final(node).step_count() <= old(node).step_count() + 1,
        result.is_ok() ==> final(node).step_count() == old(node).step_count() + 1,
{
    node.step().0
}

}
