# Three exceptional Petersen parts: heavy-side pattern audit

2026-11-27. Objective: test a finite symbolic family of witnesses in the
region B>3a, without conflating a failed sufficient condition with a
counterexample. Four representative triple types (classified by induced
edges and size of the union of the underlying two-element subsets):
[0,1,2], [0,1,3], [0,1,4], [0,1,9], ascending bitmask vertex labels.

Choose a subset S of ordinary parts, all selected at mass a, and an
independent subset J of exceptional parts. Set R=N/2-|S|a
(or floor(N/2)-|S|a for integers). Require 0<=R<=sum_{j in J} b_j.
Sort J by d_j=|N(j) intersect S|; greedily take mass z_j up to b_j
until total R is reached. The cost is exactly

    a² e(S)+a sum_j d_j z_j.

There are no exceptional-exception edges. An exchange of mass from a
higher-degree to a lower-degree unsaturated part never increases cost,
so the greedy step is optimal within this pattern. For real parameters
the witness and cost are piecewise linear/quadratic on regions defined
by capacity comparisons; the inequality 50 cost<=N² certifies each such
region, not just sampled points. This restricted pattern class does not
allow partial ordinary parts or adjacent exceptional selections.

Exploratory JS: a=2, each exception 0..12, B>6; 2113 ordered triples
per type, 8452 total. Pattern successes by type: 2003, 2000, 1975, 1986
=7964/8452 (94.23%). Remaining 488 points are unclassified by this
construction, not alleged counterexamples. Some have zero exceptional
parts and are already covered by the two-exception theorem; this
demonstrates the pattern restriction rather than a mathematical gap.
A Rust test reproduces counts and checks each unresolved case with
the exact weighted oracle. CI pending; no claim that fallback passed.
The discrete sample is not proof of the entire heavy-side region.
Next: derive all-ratio certificates allowing partial ordinary parts,
or use a polyhedral partition of weights and exact polynomial bounds.
A complete theorem requires coverage of the entire domain and literature
audit. Manuscript compilation for earlier notes passed run 46072555139.
No new publication claim.

## Correction — 2026-11-27 16:08 local

The exploratory JS code accidentally shadowed the third weight with a
neighbor-degree variable. Rust job 140753495441 checked valid witnesses
for ALL 8452 points, with counts [2113,2113,2113,2113], fallback=0; it
failed only the incorrect expected-count assertion. Re-running JS with
an explicitly named degree and independent weights array reproduced
all four counts. The regression expectations have been corrected.
There are no unresolved points in this particular grid. This does not
establish coverage for arbitrary real weights or prove the conjecture.
