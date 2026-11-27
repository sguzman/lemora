# Weighted blow-up exact minimization (screening pass 2)

2026-11-27. Goal: build a reusable exact oracle for weighted constructions,
without allocating all vertices of a blow-up. Budget: base <=20 vertices,
integer part sizes <=10^6, one Rust and one Lean CI job. Worst-case cost is
exponential in base size; do not claim a polynomial-time graph solver.

Given a simple base graph H, replace vertex i with an independent part of
size w_i, and each base edge with a complete bipartite graph. An induced
half is represented by integers 0<=x_i<=w_i with sum x_i=floor(sum w_i/2).
Its edge count is Q(x)=sum_{ij in E(H)} x_i x_j.

If two parts i,j are both strictly between their bounds, transfer an
integer t from j to i. The feasible interval has integer endpoints
-a<=t<=b with a,b>0. Along this interval Q(x+t(e_i-e_j))=Q(x)+dt-ct²,
where c is 1 if ij is an edge and 0 otherwise. If d>=0 choose -a;
otherwise choose b. The objective cannot increase and at least one part
becomes full or empty. Iterating strictly decreases the number of partial
parts. Therefore some minimum has at most one partial part.

The solver enumerates all full-part subsets, then tests the only feasible
remainder in each available partial part. For h base vertices it tests at
most (h+1)2^h candidates. We preserve a minimizing witness and compare to
materialized-graph enumeration for small cases, including graphs that are
not triangle-free (the rounding argument does not require triangle-freeness).
Large equality controls: C5 with five parts of size 10^6, Petersen with ten
parts of size 10^6. These are existing extremizers, not new constructions.

Literature: the rounding principle is known, e.g. Razborov, More about
sparse halves in triangle-free graphs (2022), https://arxiv.org/abs/2104.09406;
Norin and Yepremyan, https://arxiv.org/abs/1311.5818. Existing weighted
censuses such as https://github.com/cormundus/erdos-128-census already
use this reduction. Do not claim originality or a paper-worthy result.
The established general constant 27/1024 remains above 1/50; more recent
claims including 0.02587 (conditional on cited max-cut theorem) at
https://github.com/pma1999/erdos-128-sparse-halves and 0.0261 at
https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-26-000048
need independent review.

Lean: Exchange.lean isolates the scalar endpoint argument. Full graph
rounding, exact original target equivalence and novelty are not verified.
Rust and Lean tests pending CI. Next: inspect prior census and identify
a genuinely different structural family or rigorous certificate; prioritize
mathematical improvement over repeating known weighted searches.
