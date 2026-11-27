# Continuous middle-region triangulation audit

2026-11-27. Normalize ordinary weight a=1 (a=0 handled by heavy tail).
Use coordinates (x,y,z)=(b,b+c,B) so 0<=x<=y<=z, 3<=z<=26.
The target threshold is (7+z)^2/50. The tangent at z=3 is
L(z)=(2z+4)/5; the difference is (z-3)^2/50>=0.

Partition the domain into unit cubes and Freudenthal tetrahedra
(vertices given by a cube's lower corner followed by incrementing
the three coordinates in permutation order). The order constraints
x<=y<=z align with this triangulation; retain tetrahedra whose four
vertices meet them. Every point of the domain belongs to at least
one retained tetrahedron: order the fractional parts in decreasing
order, using tie order consistent with the coordinate inequalities.
Boundary points are included by closure. Exactly 17549 tetrahedra
per representative triple.

For each tetrahedron, seek a single heavy pattern from HEAVY_PATTERNS
with the same ordinary full subset and independent exceptional support
at all four vertices. Greedy fill at each vertex, require feasible
half and cost <=L(z). Interpolate all four selected mass vectors
barycentrically. Capacity and total mass constraints are affine;
ordinary selected masses are constant and exceptional support is
independent, so cost is affine in exceptional mass. Consequently the
entire continuous tetrahedron satisfies cost<=L(z)<=target.
Integer weights follow by exchange rounding after reducing to floor half.

Exploratory exact-integer JS (doubled masses, no float threshold):
17549 cells per type; uncovered counts 2,2,6,19 respectively,
70167 of 70196 certified by a shared pattern. The Rust regression
reproduces these counts; CI pending. The separate experimental
longest-edge bisection with denominator 4096 and depth cap 10
left 3,3,14,854 uncertified leaf cells by type. This is NOT a
failure of the conjecture; a common pattern or the tangent threshold
may be too restrictive. In particular, more subdivisions can yield
more residual leaves. No claim of full coverage. Need stronger
symbolic treatment near B=3, or use locally chosen tangent lines
and mixed-witness convex certificates. Preserve actual gaps rather
than report a percentage as a theorem.

Next: verify exact initial triangulation regression, focus on the
uncovered cells (particularly two-edge exception type), and formalize
the full family only if all cells or their replacements are proven.
Literature/novelty review still outstanding.
