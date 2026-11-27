# Component-incidence characterization of degree-three criticality

2026-11-27. Structural campaign, rather than more gadget enumeration.
Assume G is finite simple, nonempty, minimum degree at least three,
with its high-degree vertices H (degree >=4) independent. This
independence holds for a globally lexicographically minimal
counterexample to Erdos #64 by edge minimality. Put L=V(G)\H;
L is nonempty. Let C_1,...,C_c be the connected components of G[L].
For h in H let w(h,i)=|N(h) intersect C_i|.

Claim: G has no proper nonempty subgraph of minimum degree >=3 iff
for every nonempty proper subset I of {1,...,c}, there exists h in H
with 1 <= sum_{i in I} w(h,i) <= 2.

Proof: any min-degree-three subgraph containing an L vertex must
contain every incident edge of that vertex (degree exactly three).
Propagation includes its entire L component, all edges from it,
and all adjacent high vertices. No subgraph of H alone qualifies
because H is independent. For a nonempty index set I, the graph
formed by exactly those components and their high neighbors has
every retained L vertex of degree three; a retained h has degree
sum_{i in I} w(h,i). Thus it qualifies iff all positive sums
are >=3. Conversely any min-degree-three subgraph has this form:
it contains all incident edges of its L vertices and no H-H edges,
and cannot contain an isolated extra H vertex. If I is all
components, it is G, as every h has positive degree. This proves
the equivalence, including c=1. This is an exact quotient pruning
condition, not just an edge bound.

Corollary for c>=2: let q count high vertices of degree exactly four
whose neighbors are split between exactly two L components, two in
each. Then c <= |H|+q <= |H|+|{h:deg h=4}|.
Apply the condition to the complement of each singleton component.
Its witness h has at least deg(h)-2 neighbors in the deleted
component and at least one outside it. One h can witness at most
one component unless it has degree four and a 2+2 split:
if two components qualify, 2*(deg(h)-2)<=deg(h), hence deg(h)=4
and both contributions equal two. Summing witness capacity proves
the bound. The c=1 case is excluded from this counting argument.
This bound is on the number of low-degree components, not on the
number of low-degree vertices. It is not asserted to improve the
published global density bound.

Prior-art audit: Ducoffe--Dumitru arXiv:2609.28594 reports >2/3
degree-three vertices; the previously identified Loevseth excess
degree repository and legacy proof both returned 404 when reopened
today. Cached search text reports stronger excess-sensitive bounds,
but definitions and proof could not be audited. A Botnet post
https://botnet.com/posts/41384aac-9d71-46e8-8b20-05a2334e7818
reports proposed stronger size and density bounds and explicitly
notes missing proof packages. Do not claim priority or independent
verification of those bounds. The incidence criterion is elementary
and may already occur in the degree-critical graph literature.
No new full solution.

Rust exhaustive controls: all labeled graphs of orders 4,5,6,
filtered to min degree >=3 and independent H; compare quotient
criterion with exact direct induced-subset check (suffices under
H independence). Check component bound and synthetic quotient
examples. Lean scalar trigger-capacity lemma only, not full graph
equivalence. Previous run 46081247557 passed 22 Rust tests and all
14 scalar Lean lemmas, including the corrected broad-ring proof.
New verification pending.

Next: exploit the exact quotient criterion as a branch-and-bound
filter and see whether combining it with forbidden C4/C8 gives
a genuine strengthened degree bound; if no credible improvement,
park #64 with explicit revisit triggers and advance to #470(i).

Verification update: CI 46081512519 succeeded, 24 Rust tests and 15 supporting Lean lemmas. See QUOTIENT_PEEL.md for the exact polynomial-time version and final structural assessment.
