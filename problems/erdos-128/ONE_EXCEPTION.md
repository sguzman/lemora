# A complete one-exceptional-part Petersen family

2026-11-27. Goal: replace isolated interpolation examples by a proof for
an unbounded one-parameter family. Consider the Petersen graph on the
ascending two-element bitmasks of {0,1,2,3,4}, with disjointness adjacency.
Assign mass b>=0 to vertex 0 and equal mass a>=0 to each other vertex.
Every such blow-up admits a sparse half. This is a restricted family,
not an assertion about all weighted Petersen graphs or all triangle-free
graphs. By vertex transitivity the exceptional vertex can be arbitrary.

For real weights let N=9a+b and k=N/2. For integer weights use k=floor(N/2).
If b>=a, select all of parts 1,2,3,4 and mass k-4a of part 0.
This quantity is nonnegative and <=b; the latter follows from
(a+b)/2<=b. The induced base edges are exactly 1-4 and 2-3,
so the half spans 2a²<=N²/50.

If b<=a, select all of parts 1,2,3,4,5 and reduce the selection of
part 1 by d=5a-k. Here 0<=d<=a (also for integer floor-half).
These parts induce exactly 1-4 and 2-3, so the cost is 2a²-ad.
Since d>=(a-b)/2, we have

 N²-50(2a²-ad) >= (a-b)²+5a(a-b) >= 0.

Both constructions apply for a,b arbitrary nonnegative real values,
and for integer blow-ups including odd N. The Rust witness is restricted
to the existing finite arithmetic budget, and tests 1111 small pairs
plus large boundary cases against the exact oracle where feasible.
The two scalar cost inequalities are written in Lean; graph-level
witness feasibility, adjacency enumeration and symmetry are not yet
kernel checked.

Literature boundary: Norin and Yepremyan, Sparse halves in dense
triangle-free graphs, arXiv:1311.5818, theorem 6.3 covers graphs sufficiently
close to a balanced Petersen blow-up. Razborov, More about sparse halves
in triangle-free graphs, arXiv:2104.09406, proves other structural cases.
The present simple all-ratio family may be covered by existing results;
no novelty or publication claim. The proof is a useful milestone toward
more general unequal-part families. A short LaTeX research note records
the argument, explicitly not a submission-ready paper. Next: generalize
to two exceptional parts, classify their adjacency types, and seek a
complete symbolic region partition. Compare known weighted results.
