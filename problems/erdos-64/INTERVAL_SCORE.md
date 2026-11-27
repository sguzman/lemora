# General interval-score obstruction for cubic replacement graphs

2026-11-27. Extension of MIXED_GADGETS.md. Let B be a finite nonempty
simple bridgeless cubic graph. At each vertex replace it by a gadget
with three labeled ports, including possibly the same single vertex
for all ports. Assume that each pair of distinct port labels admits
simple internal paths of every integer length in [a,b] (a=b=0
allowed for coincident ports, with the trivial path). These may be
subintervals of the actual spectra. Assume that the replacement uses
disjoint gadgets and one external edge per base edge.

For each vertex v and pair of port labels ij define
s_v(ij) = (b_v(ij)+1)-2(a_v(ij)+1).
If the sum of s_v(ij) over all vertices and all three pairs is
nonnegative, the expanded graph contains a power-of-two cycle.

Proof: choose a uniformly random even edge subset F of B. Each edge
is present with probability 1/2 by cycle-space translation (all edges
are nonbridges). At a cubic vertex the only local patterns are 000,
110,101,011. The three pair probabilities must each be 1/4, by the
three equations from the edge marginals, and the empty pattern also
has probability 1/4. Consequently the expected total score of F
is one quarter of the stated sum. If every simple cycle had strictly
negative score, every nonempty even subset would have strictly
negative score (the components of an even subgraph in a subcubic
graph are vertex-disjoint simple cycles). The empty subset has score
zero, and some nonempty even subset exists, contradicting the
nonnegative expectation. Thus there is a simple cycle C with score
>=0. Let L and U be the sums of a+1 and b+1 along C. Its score
is U-2L. Every integer length in [L,U] lifts to a simple cycle in the
expanded graph, by independent choices in disjoint gadgets; the
trivial path for a coincident port is allowed. Since L>=3 and U>=2L,
there is a power of two >=4 in the interval (for L=3, choose 4).
This proves the theorem.

For the standard gadgets, using Garcia arXiv:2609.04686v1, Lemma 3.2:
- bare vertex (all ports coincide): pair scores (-1,-1,-1), sum -3.
- triangle (three different ports): intervals [1,2], scores (-1,-1,-1).
- H7: intervals [2,6],[2,6],[3,6], scores (1,1,-1), sum 1.
- H15: intervals [3,14],[3,14],[5,14], scores (7,7,3), sum 17.

Corollary: every bridgeless cubic base expanded using these four
types has a dyadic cycle if n7+17*n15 >= 3*(nBare+nTriangle).
In particular H15 at >=15% of vertices suffices even if all others
are bare or triangles. H7 at >=75% also suffices in that case.
These thresholds are sufficient, not necessary, and say nothing
about avoiding a prescribed finite subset of powers.

Bridge extension: choose a leaf bridge-block as in MIXED_GADGETS.md.
At its unique degree-two vertex only the pair of surviving ports
occurs, with probability 1/2. Replace that vertex's three-score sum
in the global criterion by twice the score of the surviving pair.
All other vertices retain the same contribution. This yields a
local block criterion, not a global density bound for arbitrary
bases with bridges.

The proof is an informal graph-theoretic derivation. Lean checks
the scalar probability uniqueness and count inequality, not the
cycle-space uniform measure or graph-lifting argument. Rust tests
verify the local pair distribution and score condition by finite
controls. Previous CI 46077313705 passed 14 Rust tests and 9 Lean
lemmas, with only propext/Quot.sound in theorem axiom reports.
New checks and manuscript compilation are pending. No full
Erdos #64 solution. Novelty unconfirmed: Garcia provides the
window calculus, and related fixed-length orientation averaging
is independently reported at
https://www.trureturing.org/research/garcia-2026-erdos64-agl29-orientation/
and /garcia-2026-erdos64-agl31-orientation/; neither is claimed
to be superseded by this full-avoidance criterion.

Next: exploit this necessary score condition to narrow the search
for noninterval or narrow-spectrum gadgets; investigate whether
existing minimal 24-vertex graphs yield suitable three-port
components, without duplicating published small graph census.

Verification update: manuscript CI 46080473591 completed successfully. Previous Rust job passed 15 tests; supporting Lean run still pending at this checkpoint.
