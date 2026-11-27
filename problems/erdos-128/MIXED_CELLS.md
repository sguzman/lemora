# Mixed-witness certificates with variable total mass

2026-11-27. Extends TRIANGULATION.md to cells whose vertex total masses
are different. Let w_i denote the weight vector at corner i, N_i its
total mass, x_i a feasible half of w_i, and Q the induced-edge quadratic.
For every convex combination, w=sum lambda_i w_i, x=sum lambda_i x_i
is feasible at half the total N=sum lambda_i N_i. Expanding both
quadratics gives the following exact sufficient conditions:

  50 Q(x_i) <= N_i²
  50 B(x_i,x_j) <= 2 N_i N_j   (i<j)

where B is the symmetric mixed edge form defined in CONVEX.md. These
inequalities guarantee 50 Q(x)<=N² throughout the tetrahedron. In
contrast to the common-pattern affine certificate, corner witnesses
can use different ordinary parts and adjacent exceptional parts.
The condition is sufficient only; failed searches do not disprove
the conjecture or even this certificate class with unrestricted witnesses.

At each corner use doubled integer capacities, enumerate full-part
subsets and at most one partial part, retain distinct feasible witnesses
below threshold, and select one witness per corner with all six mixed
inequalities by backtracking. This is exact for the finite candidate
class, not for all possible feasible witnesses. The exchange argument
guarantees an endpoint minimizer of Q but does not guarantee a
compatible tuple of endpoint witnesses when cross constraints are added.

Exploratory JS using exact integers certifies 14 of the 29 initial
gaps; remaining counts by triple type [0,1,2], [0,1,3], [0,1,4],
[0,1,9] are [1,0,6,8]. Hence 70181/70196 initial cells are covered
by one of the two certificate methods. All counts are provisional
until CI. Rust reproduces the enumeration, cross-checks and expected
counts and prints the residual tetrahedra. No new theorem or stop
milestone claimed. Next: apply scaled diagonal-budget or exact
quadratic certificates, subdivision with mixed witnesses, and
analytic treatment around equality. Need verify full graph reduction
and literature before presenting a complete family theorem.
