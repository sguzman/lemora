# Two exceptional Petersen parts: complete restricted family

2026-11-27. Let eight parts have size a>=0 and two exceptional parts
have sizes b>=c>=0. Total N=8a+b+c. Petersen automorphisms induced by
permutations of the underlying five-element set act transitively on ordered
adjacent pairs and on ordered distinct nonadjacent pairs. Thus label the
heavier exception 0 and the lighter exception j=5 (adjacent) or j=1
(nonadjacent), using ascending two-element bitmasks.

Let k=N/2 (real) or floor(N/2) (integer). The following supports are
checked directly against disjointness adjacency:

| pair | heavy support | induced edges | light support | induced edges | trim |
|---|---|---|---|---|---|
| adjacent | 0,1,2,3,4 | 1-4,2-3 | 1,2,6,7,8 | 1-7,2-6 | 1 |
| nonadjacent | 0,2,3,4,7 | 2-3,3-7 | 2,4,5,7,8 | 4-8,5-7 | 4 |

If b+c>=2a, use the four ordinary parts in the heavy support completely,
plus k-4a from part zero. This lies in [0,b] since k-4a<= (b+c)/2<=b.
Part zero is isolated within the support, so cost is 2a² <= N²/50.

If b+c<2a, take the five ordinary parts in the light support and remove
d=5a-k from its trim vertex (degree one in the induced support).
Since N>=8a, 0<=d<=a, including integer floor. The cost is 2a²-ad.
Put delta=2a-b-c. Then 2d>=delta and

N²-50(2a²-ad) >= delta²+5a delta >=0.

All parameter values are covered, not merely the equal or nearby cases.
This proves the restricted family for real and integer weights, including
odd totals and zero parts. No arbitrary Petersen weighting or general
conjecture claim. The proof is a straightforward extension of ONE_EXCEPTION;
novelty relative to established weighted and stability results remains
unverified. Tests: 972 triples (both pair types), plus extreme cases.
Lean support enumeration and scalar inequalities written; equivalence of
the explicit edge list to the abstract graph and the full theorem still
need formalization. Manuscript extended and Nix paper CI added; pending.

Next: explore three exceptional parts or general independent-set based
support certificates. First compare prior exact Petersen weighted results
to avoid re-proving a known theorem; check CI and manuscript PDF.
