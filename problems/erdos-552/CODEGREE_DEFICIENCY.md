# General codegree deficiency and spectral concentration

2026-11-28 UTC. Elementary necessary conditions for arbitrary simple C4-free graphs, not a polarity assumption. No novelty claim or solution to #552.

Let m be the number of vertices, A the adjacency matrix, d_v the degrees, delta and Delta their minimum and maximum. Let B be the symmetric zero-diagonal 0-1 matrix whose off-diagonal entry B_uv=1 precisely when u,v have no common neighbor. Since two distinct vertices have at most one common neighbor, exactly

A²=J+diag(d_v-1)-B.

The row sum b_v of B is m-1-sum_{u adjacent v}(d_u-1). In particular if delta>=2, 0<=b_v<=m-1-d_v(delta-1), and Delta<= (m-1)/(delta-1). Assume delta>=sqrt(m)-C for fixed C>=0 and sufficiently large m. Write x=sqrt(m). Then Delta<=x+C+1+O_C(1/x), since (x²-1)/(x-C-1)=x+C+1+((C+1)²-1)/(x-C-1). Consequently all degrees are x+O_C(1); each b_v<=m-1-delta(delta-1)=O_C(x). The total number of missing unordered codegree pairs is O_C(m^(3/2)). This is a small fraction of all pairs, but not a constant number per vertex.

## Spectral consequence

Let E=A²-J-(delta-1)I=diag(d_v-delta)-B. The two terms have disjoint support, so

||E||_F² = sum_v(d_v-delta)² + sum_v b_v = O_C(m^(3/2)).

Also ||E||_op <= Delta-delta + max b_v = O_C(sqrt(m)) (symmetric row-sum norm bound for B). Let a_1>=...>=a_m>=0 be the ordered eigenvalues of A², and mu_1>=...>=mu_m those of A²-J. Rank-one interlacing gives a_i>=mu_i>=a_(i+1). For each a_i (i>=2) above delta-1, its squared deviation from delta-1 is bounded by that of mu_(i-1); for each below delta-1, by that of mu_i. Since a_i are ordered, the two sets of comparison indices are disjoint. Thus

sum_{i=2}^m (a_i-(delta-1))² <= ||E||_F².

And a_2<=mu_1<=delta-1+||E||_op=O_C(sqrt(m)). Every adjacency eigenvalue except one of largest absolute value is O_C(m^(1/4)); the largest is Theta(sqrt(m)) by the degree bounds. Moreover for any fixed epsilon>0, at most O_C(sqrt(m)/epsilon²) nonleading squared eigenvalues differ from delta-1 by more than epsilon sqrt(m). In other words a 1-o(1) fraction of all eigenvalues of A has magnitude (1+o(1))m^(1/4), in the empirical concentration sense. These bounds are necessary, not sufficient, and do not impose integral eigenvalues or reconstruct a plane. They allow many exceptional eigenvalues.

## Literature boundary

He, Ma and Yang's stability result (https://researchportal.hkust.edu.hk/en/publications/some-exact-results-on-4-cycles-stability-and-supersaturation/) applies for large even q at m=q²+q+1 and edge count above q(q+1)²/2-0.2q. Constant deficit minimum degree only supplies an edge count within O(m) of the extremal scale, not O(sqrt(m)), and arbitrary orders are required. A recent November 2026 preprint (https://hexagonmath.org/pdf/2611.00176v1) advertises stability at q²+q for fixed/small edge deficit b with q>=10^18(b+1)^16, also too narrow. These statements were checked via indexed abstracts/excerpts, not complete proof audit. No general stability theorem inferred. In particular no use of prime gaps alone as evidence of nonexistence.

## Verification

Exact integer codegree diagnostic checks matrix symmetry/loops and at most one common neighbor, then computes degrees, missing-codegree rows, and squared Frobenius norm. Tests all 1,024 simple labeled graphs on five vertices against an independent 4-cycle predicate and direct matrix products; also checks prime-order polarity examples. Tests pending CI. Next explore whether algebraic constraints on the sparse missing-codegree matrix can force forbidden orders, or whether a construction outside induced polarity graphs can fill the gap. Do not claim near-spectral concentration implies exact finite geometry.

CI 46099084393 passed all four Rust tests. Follow-up: CYCLIC_SUM_GRAPHS.md investigates a distinct construction route, without assuming all near-optimal graphs have a sum model.
