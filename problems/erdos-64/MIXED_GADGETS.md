# Full H7/H15 mixture obstruction via cycle-space averaging

2026-11-27. Restricted construction theorem (informal proof).
Every expansion of a nonempty finite simple cubic graph in which
each vertex is replaced by either Garcia's H7 or H15 gadget, in
any orientation, contains a cycle of length a power of two.

Source for the exact cycle lifting and path intervals: Garcia,
arXiv:2609.04686v1, Lemma 3.2 and Section 5, full-text HTML
https://www.researchgate.net/publication/414038883_Small_graphs_without_power-of-two_cycles_a_lower_bound_of_24_a_correction_to_a_construction_of_Exoo_and_explicit_bounds_for_fk/download
Lemma 5.2 is a fixed-length counting obstruction for H15 and
64-cycles. The proof below uses all even subgraphs rather than
a fixed length. This is an elementary consequence of the window
calculus; novelty not established. No claim of general conjecture
resolution, publication readiness, or prize eligibility.

Proof. Choose a connected component of the cubic base. Delete all
bridges. The components contract to a tree; if there are bridges
choose a leaf component B, otherwise choose the whole connected
component. In the latter case B is cubic. In the former case
exactly one original bridge meets B; every vertex has degree
three in B except its endpoint, of degree two. B is bridgeless,
since each original nonbridge belongs to a cycle avoiding all
bridges. Write n=|V(B)|, m=|E(B)|. The no-bridge case has n>=4
and m=3n/2; the leaf case has 2m=3n-1 and n>=5 (n is odd and
there is a degree-three vertex; a singleton cannot have just
one incident bridge in a cubic graph).

Each vertex has a distinguished incident port u in the original
cubic base. Let c count vertices whose port is an edge of B.
Then c=n in the cubic case and c>=n-1 in the leaf case. In
both cases 2c>m.

Choose uniformly an even edge subset F of B (every vertex has
even degree in F), including the empty subset. Each edge e
lies in a cycle D in B; symmetric difference by D is a bijection
of even edge subsets toggling e. Thus each edge is present with
probability 1/2. Since B is subcubic, F decomposes into vertex-
disjoint simple cycles. Let a(F) count distinguished ports
present in F, with multiplicity by vertex, and l(F)=|F|.
By linearity of expectation E[2a(F)-l(F)] = c-m/2 > 0.
Therefore some F has positive score, and some constituent
simple cycle C has 2a(C)>l(C).

Write l7,l15 for visits of C to the two gadget types, and
a7,a15 for their distinguished-port visits. The exact interval
of possible expanded cycle lengths is [L,U], with
L=4l7-a7+6l15-2a15 and U=7l7+15l15.
Because 2(a7+a15)>=l7+l15,
U-2L = (2(a7+a15)-(l7+l15)) + 4l15+2a15 >=0.
Also L>=4. The interval therefore contains a power of two,
and Garcia's lifting lemma realizes that cycle in the expansion.
QED, subject to the cited exact gadget intervals.

Verification: previous gadget CI failed because terminal_lengths
was private to a sibling module; change visibility to pub(super).
Independent JS enumeration confirmed all six intervals. Rust tests
now include mixed interval arithmetic and exact even-subgraph
averaging for K4 and a subdivided-K4 leaf block, all port assignments.
Lean scalar inequalities added; full graph-level argument, cycle
space bijection and interval lifting are not formalized. CI pending.
The result excludes the entire H7/H15 family, not arbitrary
heterogeneous gadgets (e.g. bare vertices or triangles), not
arbitrary cubic graphs, and not all potential counterexamples.
Next after owner review: investigate sparse/narrow-spectrum
two-port gadgets and/or stronger structural bounds, or park #64
if no credible route remains.

Verification update: CI 46077313705 passed all 14 Rust tests and nine supporting Lean lemmas (propext/Quot.sound only). Full graph proof remains informal.
