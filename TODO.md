# TODO

- [ ] Establish preservation for delayed stabilization replies in `SpecState::next`.
  The checked preservation lemma covers list-changing replies whose sender is
  live and whose snapshot still matches that sender's successor list. The
  reply handlers check request identity but can also accept earlier snapshots.
  A one-step counterexample starts with live nodes `0, 10, 20, 30`, clockwise
  successor lists `[5,10,20]`, `[20,30,0]`, `[30,0,10]`, and `[0,10,20]`,
  respectively, and non-live positions `5, 6, 7`. All four live nodes are
  principals. If `0` is awaiting a stabilization reply from `5`, a matching
  reply already in the network with snapshot `[6,7,10]` makes `0` install
  `[5,6,7]`, violating `OneLiveSuccessor`. This witnesses a step from an
  invariant-satisfying state. The membership runner drains its exchanges
  before joining or failing a member and dispatches current replies on their
  next edge, which rules out this execution under that scheduler. Reachability
  of the state under unrestricted scheduling remains open.
  [Preservation proof](src/system/preservation.rs) · [Reply handling](src/hosts.rs)
- [ ] Explore keeping only the highest accepted `RectifyTrigger` ID per sender
  in `HostState`. Preserve the recorded IDs across failure and rejoin. A lower
  ID would be discarded even on its first delivery if a higher ID arrived
  first. Check that this rule preserves at-most-once handling and eventual
  liveness of installed predecessors, and prove that the newer notification
  supplies the progress needed for round-two convergence under the existing
  dispatch fairness predicate.
  [Host model](src/hosts.rs) · [Rectification proof](src/system/convergence/rectification.rs)
- [ ] Explore an exactly-once network interface for the protocol model. Prove
  that an implementation transport gives at-most-once dispatch per send and
  eventual dispatch between continuously live endpoints. Specify what happens
  to in-flight packets across failure and rejoin, and check whether the transport
  guarantee can replace host-side `RectifyTrigger` deduplication.
- [ ] Describe the lookup/join protocol fully
