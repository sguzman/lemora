# Three-edge cuts: closure types and aligned spectra

2026-11-27. Literature check: arXiv:2609.28594 (Ducoffe–Dumitru,
minimal counterexamples) and arXiv:2609.04686 (Garcia, vertex
replacement window calculus) are relevant prior art. Search for this
specific aligned triple closure argument did not establish novelty.
No claim of original theorem.

Let a minimum-order hypothetical counterexample G have a cut of
exactly three edges with all three endpoints distinct on each side,
labeled 0,1,2 to align cut edges. Let P^A_ij, P^B_ij be sets of
simple internal terminal path lengths. Any crossing cycle traverses
an even number of cut edges, hence exactly two; its length belongs
to P^A_ij + P^B_ij + 2 for a common unordered label pair ij.
Conversely these paired paths always lift to a simple crossing
cycle. Internal cycles are unaffected.

## Star closure
Add a new vertex adjacent to the three distinct terminals of a
side. This restores min degree >=3 and is smaller than G because
the opposite side has at least three vertices. A dyadic cycle in
the closure must use the new vertex, giving some terminal pair
and length p=2^k-2. This holds on both sides, but the pairs may
differ. Even for the same pair, two such star paths yield a
crossing length congruent to 2 mod 4, not a dyadic cycle >=4.
If one side has a star path 2^k-2, the opposite side must lack
a path of length 2^k for that pair.

## Path closure (independent terminals only)
If a side's three terminals are pairwise nonadjacent, choose any
middle terminal j and add edges ij and jk, where i,k are the
other terminals. All degrees are restored (middle gets +2).
This is a smaller simple graph, so it contains a dyadic cycle
using at least one new edge. There are precisely two possibilities:
- Exactly one new edge: the corresponding pair ij or jk has
  an internal path of length 2^t-1.
- Both new edges: the pair ik has an internal path of length
  2^t-2 avoiding j, because the cycle is simple.

Let D be the set of pairs having any path of length 2^t-1.
For every choice of j with ij,jk absent from D, the pair ik must
have a 2^t-2 path avoiding j. In particular, if D is empty,
all three pairs have such paths; if D consists of one pair ik,
that pair also has a 2^t-2 path avoiding the third terminal.
These are necessary constraints, not a sufficiency test.
When both sides have a 2^t-1 path for the same pair and exponent,
the crossing length 2^(t+1) is forbidden, so their pair-specific
dyadic closing exponent sets are disjoint.

Rust implements exact aligned triple-spectrum composition and
exhaustively checks all 4096 pairs of four-vertex sides, plus
finite arithmetic controls. No frontier graph enumeration.
Lean checks scalar identities, not graph-level lifting.
CI pending. Next: use path-spectrum restrictions to screen
vertex-replacement gadgets (audit Garcia's exact window calculus
first); do not confuse partial length avoidance with a full
counterexample. Cases with repeated endpoints or existing terminal
edges require separate reasoning.
