# Weight-neighborhood certificates

2026-11-27. Sustained research direction: exact covering of weight space by
certified sparse-half witnesses, rather than heuristic max-min hill climbing.

Let H be triangle-free, w,w' nonnegative weight vectors of equal total N,
k=floor(N/2) for integer blow-ups (k=N/2 in the continuous version).
Let x<=w have total k, and Q(x)=sum over edges ij of x_i x_j.
Clip x coordinatewise to z=min(x,w'), then refill to y<=w' of total k.
Write x=z+a, y=z+b, with a,b>=0, each of mass d. This is possible
because total capacity of w' is N. Also d<=TV(w,w')=sum_i (w_i-w'_i)_+.

Since all edge coefficients are nonnegative,
Q(y)-Q(x)<=Q(y)-Q(z)<= (k-d)d+Q(b).
The cross term is bounded by the product of masses because each ordered
pair in the expansion occurs at most once. Weighted Mantel gives Q(b)<=d²/4:
merge the mass of two nonadjacent positive-support vertices into the one
with the larger weighted neighbor sum. This does not decrease Q, and
reduces support; terminate at a clique of size <=2. The product of its two
weights is at most d²/4 by AM-GM. Thus

    Q(y) <= Q(x)+kd-3d²/4.

For d<=r<=2k/3 the added term is increasing, so any weight vector at
TV distance <=r has a sparse half whenever

    50 (4Q(x)+4kr-3r²) <= 4N².

This is sufficient, not necessary; a failed certificate is inconclusive.
No reliance on an optimized witness: any feasible x suffices.

Integer benchmark: Clebsch graph, 16 parts of size 100, N=1600, k=800,
known minimum Q=40000. The bound certifies every integer weighting of
total 1600 within TV radius 14. Radius 15 is not certified by this bound.
Normalized radius 0.00875; for continuous normalized weights the same
proof applies with k=1/2. Rust regression pending. The test validates
all pairs of compositions of 4 into four parts for every triangle-free
labelled four-vertex graph, and the Clebsch control. No new conjecture
bound and no assertion of novelty.

Prior work: Norin–Yepremyan (https://arxiv.org/abs/1311.5818) treats
weighted sparse halves and stability, Razborov (https://arxiv.org/abs/2104.09406)
gives general bounds, and https://github.com/cormundus/erdos-128-census
reports weighted hill-climbs on all connected triangle-free graphs through
7 vertices and named sporadic families. The original statement is confirmed
at https://www.erdosproblems.com/128; exact prize polarity and pinned Lean
statement still require checking. The continuity argument is elementary;
compare to prior stability methods before claiming novelty. The goal is
a reusable exact certificate engine that can cover parameter regions,
not merely a finite grid. Near equality the radius may be zero; such
regions require symbolic inequalities or separate structural arguments.

Lean: scalar monotonicity on [0,2k/3] added to Exchange.lean; full weighted
Mantel, clipping and transport formalization remain pending. A meaningful
new certified parameter region beyond known results would trigger a
LaTeX milestone note; this elementary control alone does not justify one.
