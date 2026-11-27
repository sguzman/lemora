# Scaled diagonal-budget certificates for continuous hulls

2026-11-27. Objective: certify a multidimensional convex hull beyond the
coefficientwise condition; avoid the unsound inference that pairwise
copositivity implies global copositivity. Budget: <=64 witness vertices,
positive integer scaling <=10^6, one Rust and one Lean CI job.

As in CONVEX.md, set u_i=T-Q(x_i), e_ij=max(0,B(x_i,x_j)-2T).
If all u_i>=0, a sufficient condition for a nonnegative deficit on the
whole simplex is existence of positive d_i with

    2 u_i d_i >= sum_{j != i} e_ij d_j   for every i.

Indeed for each pair, from (sqrt(d_j/d_i) a_i -
sqrt(d_i/d_j) a_j)^2>=0,

    e_ij a_i a_j <= (e_ij/2)[(d_j/d_i)a_i^2+(d_i/d_j)a_j^2].

Sum over pairs and apply row budgets. This proves the deficit is
nonnegative for every nonnegative coefficient vector, and hence for
every convex combination. The certificate is sufficient, not necessary.
It is an application of the known scaled diagonally dominant matrix
criterion; the proof does not require graph structure beyond Q.

Counterexample to pairwise-only checking: u=(1,1,1), e_ij=2 for i!=j.
Every pair is copositive but at (1,1,1) the deficit is -3.
The implementation accepts an explicit scaling and uses exact integers;
it does not yet search for scalings or prove that none exist.

## Petersen two-dimensional control

Use the two witness pairs from SEGMENTS.md and add
w2=(10,9,12,6,8,14,10,12,9,10), x2=(10,0,0,0,8,0,10,12,0,10).
The three weight vectors are affinely independent: their differences
from w0 are not proportional (coordinate 1 distinguishes them).
At total 100, T=200, deficits u=(22,4,20). Positive excesses are
e01=16, e12=6, e02=0. For d=(3,8,2) the row budgets are
132>=128, 64>=60, 80>=48. Both the coefficientwise and unscaled
row test fail, but the scaled certificate proves the continuous triangle.
The previous line-segment example is a face of this region.
All numbers checked by exploratory JS; Rust regression pending.
This remains a known graph family, not a novelty or paper claim.

The elementary criterion is standard (scaled diagonal dominance /
generalized diagonal dominance); no original-mathematics claim.
A serious next milestone needs a complete nontrivial parameter
family or new structural result, not repeated refinements of test
examples. Prioritize a bounded continuous-family certificate generator
and use it on a specific family not covered by prior results, or pivot
to a substantially different approach if the needed literature comparison
fails. Full graph-level Lean proof remains outstanding.
