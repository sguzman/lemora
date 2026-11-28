# M3-E — Near-square and fixed-norm polynomial descent barriers

2026-11-28 UTC. Reassessment of alternative pointwise proof routes after LARGE_PRIME_SEPARATION.md. These are restricted negative results, not a disproof of Sun A308734. Novelty unverified.

## 1. A counting theorem for small unrestricted coordinates

For real N>=2 and 0<=Y<=sqrt N, let A(N,Y) be the set of integers n<=N, n=7 mod8 with at least one Sun representation having min(x,y)<=Y. The parity restriction proved in Foundation.lean and PRIMITIVE_AND_LINEAR.md forces (a,c) into three possibilities; there are O(log²(N+2)) choices for b,d, since 9^b,25^d<=N. After swapping x,y if necessary, x<=sqrt N and y<=Y. Counting the choices gives the uniform bound

|A(N,Y)| <= C sqrt(N) (Y+1) log²(N+2).

It bounds distinct n, even when the choice of representation is adaptive. In particular, for any fixed epsilon>0, the integers n=7 mod8 admitting any representation with min(x,y)<=sqrt(n)/(log n)^(2+epsilon) have relative density zero. To see this, split [1,N] into dyadic intervals [X/2,X], bound their respective Y by O(sqrt X/log^(2+epsilon) X), apply the displayed bound at X, then sum O(X/log^epsilon X+sqrt X log² X). The terms X<sqrt N can be bounded by sqrt N directly. This gives O_epsilon(N/log^epsilon N) for the union. This claim permits vacuity for unrepresented n; it does not prove that the remaining integers have representations.

## 2. Near-square consequences

A strategy which fixes the smooth shift s=u²+v² and sets the larger free root x=floor(sqrt(n-s)) forces y²=(n-s)-x²<=2 sqrt(n)+1. Thus every integer covered by ANY such greedy choice of admissible shift has min(x,y)=O(n^(1/4)), and their number up to N on 7 mod8 is O(N^(3/4)log² N). Almost every integer in this progression cannot be handled by this strategy, even if the full set of smooth shifts is tried.

More generally if x is within H>=0 of sqrt(n-s), then y²=(sqrt(n-s)-x)(sqrt(n-s)+x)<=2H sqrt n. For any fixed epsilon>0, a uniform allowed gap H(n)<=sqrt(n)/(log n)^(4+2epsilon) forces y<=sqrt(2n)/log^(2+epsilon) n; the counting bound still gives density zero. Thus merely extending the greedy strategy by a sub-logarithmically thin band of near-maximal free roots does not overcome the obstruction. The same bound applies if the near-maximal free root is chosen relative to sqrt n rather than sqrt(n-s). A different argument allowing substantially wider ranges is not ruled out.

Concrete example: n=607 has the valid Sun representation 9²+2²+9²+21²=607. Exact enumeration of all 18 admissible smooth-exponent tuples with s<=607 (using the three parity possibilities) finds none for which the residual is a square plus its largest possible square. A regression checks the exact count, representation and all greedy failures. This is a counterexample only to the greedy method, not to Sun.

## 3. A polynomial identity cannot extend fixed norm scaling or fixed norm translation

Let F=(F_1,...,F_4) be a polynomial map with real coefficients on four variables, and suppose there are fixed real m>0 and k such that

sum_i F_i(z)^2 = m sum_i z_i² + k

for every input z in U x V x Nat x Nat, where U,V are the allowed positive smooth roots. The identity extends to all real z: its difference polynomial vanishes on a Cartesian product of four infinite sets, so successive univariate polynomial identities force every coefficient to vanish. If the maximum degree D of the F_i is >=2, the homogeneous term of degree 2D on the left is a sum of squares of their leading homogeneous components (zero components for lower-degree polynomials). The right has degree two. Over the reals an identically zero sum of polynomial squares forces each square's polynomial to be zero by evaluating at every real point. This contradicts the definition of D. Hence F is affine, F(z)=Tz+w. Comparing quadratic terms yields T^t T=m I; comparing linear terms yields T^t w=0. Since m>0 makes T invertible, w=0 and k=0.

Therefore fixed positive norm scaling cannot be generalized by a globally polynomial map beyond the linear similarities previously investigated. Fixed norm translation by a nonzero constant cannot be achieved by any such map, even without smoothness constraints on outputs. For rational coefficients and finitely many such maps with positive integer non-power-of-four multipliers, the earlier finite-menu obstruction in ADAPTIVE_SIMILARITIES.md applies. This does NOT exclude rational maps with input-dependent denominators, nonconstant norm multipliers, polynomial identities valid only on restricted algebraic subfamilies, or choosing a different identity for every input. In particular it does not prove that all nonlinear descent strategies fail.

## 4. Remaining routes

The near-square and polynomial fixed-change branches do not yield universal existence. Still potentially meaningful: exploiting rational identities with variable denominators, or norm multiplication where the auxiliary factor depends on the source and preserves the required prime supports. A promising concrete subquestion is whether any sufficiently small family of auxiliary rational transformations can be made integral and supply smooth coordinates on all primitive inputs, without assuming the original conjecture. Existing finite rational similarity barriers cover fixed finite menus, not growing ones. An alternative is uniform cancellation in the full character tail; the private-prime example explains why simple shared-factor counting is inadequate. No claim of complete exhaustion yet. Next audit variable-multiplier / rational descent for actual constructive identities or a specific obstruction, then reassess the candidate with explicit revisit triggers. Full formalization and novelty outstanding.
