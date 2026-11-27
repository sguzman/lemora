# Adaptive mixed-witness subdivision

2026-11-27. Objective: close remaining 15 initial tetrahedra after the
variable-total mixed certificate (MIXED_CELLS.md). Split each failed
tetrahedron along its longest edge at the midpoint. The two children
cover the parent: in barycentric coordinates the split separates the
two endpoints according to the ordering of their coefficients. Each
child can use a different tuple of half-witnesses. Repeat to depth 6,
using denominator 64 and doubled integer capacities (exact arithmetic).
All candidate generation and pair checks are as in MIXED_CELLS.md.
Tie-breaking: scan i=0..3, j<i, retain first maximal squared length.

Exploratory JS results (initial gaps, closed initial cells, certified
descendant leaves, unresolved descendant leaves):
[0,1,2]: 1,0,6,1
[0,1,3]: 0,0,0,0
[0,1,4]: 6,4,61,11
[0,1,9]: 8,5,77,16
Thus nine additional initial cells are entirely covered. Six original
cells remain with 28 unresolved descendant tetrahedra. This is not a
counterexample or proof of the full family. The remaining leaves are
near the balanced region, where coefficientwise Bernstein conditions
can be more restrictive than necessary. The Rust regression implements
the same exhaustive candidate class and bisection and checks all counts;
CI pending. Next: use the diagonal-budget certificate with variable
total mass, or analytic local inequalities for the residual cells.
Do not stop merely for a smaller gap count; owner breakthrough stop
requires complete result or credible complete solution candidate.
