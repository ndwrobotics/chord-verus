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
  invariant-satisfying state. Reachability of that state from initialization
  is a separate obligation.
  [Preservation proof](src/system/preservation.rs) · [Reply handling](src/hosts.rs)
- [ ] Prove invariant preservation for join.
- [ ] Describe the lookup/join protocol fully
