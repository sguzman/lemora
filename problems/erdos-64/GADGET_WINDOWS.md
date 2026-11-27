# Full-avoidance obstruction for standard replacement gadgets

2026-11-27. Source: Garcia, arXiv:2609.04686v1, Section 3 (Lemma 3.2)
and Section 5, accessed as full-text HTML at
https://www.researchgate.net/publication/414038883_Small_graphs_without_power-of-two_cycles_a_lower_bound_of_24_a_correction_to_a_construction_of_Exoo_and_explicit_bounds_for_fk/download
The direct arXiv HTML endpoint failed. The exact cycle projection and
Minkowski-sum calculus are existing work, not our discovery. The paper
provides finite avoidance bounds, not a full counterexample. Its
counting obstruction (Lemma 5.2) is already known; do not claim a
related averaging argument as original.

Reconstruct the two published gadgets from their edge lists. H7 has
three attachment vertices and pair-path intervals [2,6],[2,6],[3,6].
H15 has intervals [3,14],[3,14],[5,14]. Internal graphs avoid dyadic
cycles. The Rust regressions independently enumerate these spectra.
A cubic base cycle of length l with a visits using the distinguished
attachment u has exact expanded length interval:
H7: [4l-a,7l]; H15: [6l-2a,15l].
All integers in the interval are realizable by the existing window
lemma. For a positive integer L>=4, the least power of two >=L is
strictly less than 2L unless equal to L. Hence every integer interval
[L,U] with U>=2L contains a dyadic cycle length.

Consequences:
- An all-H15 expansion of any finite nonempty simple cubic base
  necessarily contains a dyadic cycle. Every base cycle qualifies:
  15l >= 2(6l-2a), l>=3. The base has a cycle because a forest
  cannot have minimum degree 3. This rules out full counterexamples
  in this specific construction family regardless of orientation,
  while remaining consistent with arbitrary finite-prefix avoidance.
- An all-H7 expansion contains a dyadic cycle whenever some base cycle
  has at least half its visits using u. If a base is edge-transitive,
  count incidences over all cycles of any fixed occurring length l.
  Each edge is used equally often; each vertex chooses exactly one
  incident u-edge. The average number of u-visits per cycle is
  2l/3 (sum incidences n*c divided by number of cycles, with
  3n*c/2=l*Ncycles). Thus some cycle has at least l/2 u-visits.
  So edge-transitive bases with H7 at every vertex are also ruled out.
  More generally any cycle family with sum over vertices of minimum
  edge-cycle incidence >= l*Ncycles/2 suffices (cf. Garcia Lemma 5.2).

These are elementary consequences of the preprint, not an original
milestone or prize result. Exact Rust checks for the reconstructed
gadgets and bounded intervals, supporting Lean scalar lemmas queued.
Full graph-level lift is not formalized. Next: assess heterogeneous
gadgets, where an interval ratio obstruction can be applied per
base cycle, and determine whether this can yield a credible
constructive direction. No need to recreate the published SAT search.
