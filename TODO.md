# TODO

- [ ] Enforce the stabilization reply admission rule in a dynamic TCP deployment.
  The shared in-memory driver checks reply freshness before committing updates.
  The TCP theorem takes this check as a trace premise.
  [TCP driver theorem](src/implementation/network_driver/network_driver.rs)
- [ ] Explore keeping only the highest accepted `RectifyTrigger` ID per sender
  in `HostState`. Preserve the recorded IDs across failure and rejoin. A lower
  ID would be discarded even on its first delivery if a higher ID arrived
  first. Check that this rule preserves at-most-once handling and eventual
  liveness of installed predecessors, and prove that the newer notification
  supplies the progress needed for round-two convergence under the existing
  bounded dispatch premise.
  [Host model](src/hosts.rs) · [Rectification proof](src/system/convergence/rectification.rs)
- [ ] Explore an exactly-once network interface for the protocol model. Prove
  that an implementation transport gives at-most-once dispatch per send and
  eventual dispatch between continuously live endpoints. Specify what happens
  to in-flight packets across failure and rejoin, and check whether the transport
  guarantee can replace host-side `RectifyTrigger` deduplication.
- [ ] Describe the lookup/join protocol fully
