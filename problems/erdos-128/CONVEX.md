# Convex-hull certificates for continuous graph weights

2026-11-27. Objective: handle some regions touching equality, where the
transport-radius certificate has zero slack. Budget: <=20 base vertices,
<=64 witness pairs, common even total N, one bounded Rust and Lean CI
run. No frontier or full conjecture claim.

Let Q(x)=sum_{ij in E(H)} x_i x_j, and define the symmetric mixed form
B(x,y)=sum_{ij in E(H)} (x_i y_j+x_j y_i).
For finitely many nonnegative weights w^(i) of common total N, choose
feasible witnesses x^(i)<=w^(i) of total N/2. Put T=N²/50.
If Q(x^(i))<=T for every i and B(x^(i),x^(j))<=2T for every i<j,
then every convex combination w=sum_i lambda_i w^(i) has the feasible
half x=sum_i lambda_i x^(i). By expansion,

Q(x)=sum_i lambda_i² Q(x^(i)) + sum_{i<j} lambda_i lambda_j B(x^(i),x^(j))
    <= T (sum_i lambda_i)² = T.

Thus integer arithmetic on endpoint certificates proves a continuous
statement about the whole convex hull. It is sufficient only; if the
test fails, other witnesses or a finer subdivision may work. This
continuous result does not itself produce an integer half in an
arbitrary blow-up; the weighted exchange argument in WEIGHTED.md gives
an integer endpoint minimum when capacities and target are integral.
For odd totals the target floor(N/2) needs a separate rounding argument.

## Equality control

Take C5, edges cyclic, total N=10. Three weight/witness pairs:

| w | x | Q |
|---|---|---|
| (2,2,2,2,2) | (2,0,2,1,0) | 2 |
| (3,1,2,2,2) | (3,0,2,0,0) | 0 |
| (2,1,3,2,2) | (2,0,3,0,0) | 0 |

Mixed coefficients are 2,3,0, all <=4. This is a genuine two-dimensional
continuous triangle of weightings including a known equality point.
It is not a novel extremal result: C5 weighted cases are already known.
It demonstrates that interpolation can cover some equality boundaries
without any positive transport radius. Endpoint-only checking is not
sound: see the single-edge negative control in convex.rs.

## Next research

Use explicit convex-hull certificates for more difficult parameter
families; combine witness selection with exact rational polytope
subdivision. A region not covered by a certificate is not a counterexample.
Compare the method with established stability and polynomial Bernstein
coefficient methods. Full graph-level Lean formalization and novelty
assessment remain pending. Scalar segment lemma and Rust tests queued.
A substantive new region theorem, not merely this known-family control,
would justify a manuscript candidate.
