# TODO

- [ ] Establish ring uniqueness. `HostID::position` uses the low 63 bits, so
  distinct IDs can share one position. For example, IDs `5` and `5 + 2^63` can
  both join through the same contact before it stabilizes. Since the
  best-successor graph distinguishes full IDs and the invariant counts principal
  positions, two disjoint cycles over the same positions can satisfy the
  invariant. Define and enforce how ring positions identify members and
  successor references, including references to failed hosts, then prove
  `at_most_one_ring`. [Host model](src/hosts.rs) · [Ring properties](src/system.rs)
- [ ] Describe the lookup/join protocol fully
- [ ] Handle timeouts in the spec
