# M3-E — Rational descent: universal integrality and clearing denominators

2026-11-28 UTC. This note tests the rational/variable-denominator escape left by NEAR_SQUARE_BARRIERS.md. It gives an exact obstruction to globally integral rational fixed-norm transformations, and records why arbitrary rational or variable-multiplier transformations are not thereby excluded. No novelty or prize claim.

## 1. Integer-valued rational functions on an unbounded Cartesian grid

Lemma. Let S_1,...,S_d be infinite subsets of the integers, and f in Q(X_1,...,X_d). If f is integer-valued at every grid point in S_1 x ... x S_d where its reduced denominator is nonzero, then f is a polynomial in Q[X_1,...,X_d].

First take d=1. Divide numerator by denominator over Q to write f(t)=P(t)+R(t)/Q(t), with P,R,Q rational polynomials and deg R<deg Q. Choose an integer D>=1 clearing the coefficients of P. Then P(t) belongs to (1/D)Z for every integer t. If R is nonzero, for all sufficiently large |t| outside the finitely many zeros of R and Q, we have 0<|R(t)/Q(t)|<1/D. The sum cannot be integral: if it were, its difference from P(t) would be a nonzero multiple of 1/D. Every infinite subset of Z has arbitrarily large |t|, a contradiction. Thus R=0.

For general d, fix one variable X_i and view f as a univariate rational function over K=Q(X_j:j!=i). If f is not a polynomial in that variable over K, its univariate polynomial division has nonzero proper remainder. There is a finite list of nonzero polynomials in the other variables whose nonvanishing ensures that all coefficients of the division specialize, the denominator retains its degree, the numerator remainder remains nonzero, and the specialized original denominator is nonzero as a polynomial. (Clear coefficient denominators and include the relevant leading coefficients.) A nonzero polynomial over Q cannot vanish on a Cartesian product of infinite sets: prove this by induction on the number of variables using the univariate root bound. Apply this fact to the product of the finite list to choose other coordinates from their S_j satisfying all nonvanishing conditions. The resulting univariate function is integer-valued on S_i except for at most finitely many denominator zeros, yet has a nonzero proper remainder. This contradicts the d=1 case. Therefore f belongs to K[X_i] for each i.

Write f=A/B with coprime polynomials over Q. If B depends on X_i, any irreducible factor of B depending on X_i remains a nonunit over K[X_i] and does not divide A there: Gauss's lemma, or localization at the nonzero polynomials in the other variables, preserves that coprimality. This contradicts f in K[X_i]. Hence B is independent of every variable and is a nonzero constant. QED.

This lemma is about an entire Cartesian product, not integrality on a selected subsequence or integrality after multiplying by a denominator. The infinite sets may be extremely sparse; no density assumption is made.

## 2. Application to Sun fixed-norm descent

Let U={2^a3^b}, V={2^c5^d} for nonnegative integer exponents. Suppose a fixed rational map F with rational coefficients is defined and integral on U x V x Nat x Nat wherever its denominator does not vanish. Suppose also its norm satisfies

||F(z)||² = m||z||²+k

on that grid wherever defined, for constants m>0 and k (real constants suffice). By the lemma every coordinate function is polynomial; one may apply the lemma coordinatewise because the union of other denominator-zero loci is avoided by an additional finite nonvanishing specialization and then by excluding finitely many roots along the selected fiber. Equivalently use a common denominator and require integrality wherever that common denominator is nonzero; the proof above is unchanged. Clear denominators in the norm identity, and multiply by the common denominator if needed: the resulting polynomial vanishes on the whole Cartesian product, hence identically. The polynomial fixed-norm argument of NEAR_SQUARE_BARRIERS.md implies F(z)=Tz, T^tT=mI, k=0. In particular no globally integral rational fixed nonzero norm translation exists, and no fixed norm scaling is obtained beyond the earlier rational linear similarities.

If in addition m is a positive integer not a power of four, the earlier finite similarity obstruction applies to any fixed finite menu of such globally integral maps, even with adaptive output-coordinate assignment. It does not apply to a finite menu of maps that are only integral on selected input-dependent subsets, nor to an infinite menu, variable norm multipliers or transformations defined on a lower-dimensional algebraic subfamily.

For clarity, norm identities over Q themselves do allow genuinely nonlinear rational maps: for example rotate the first two coordinates by the rational orthogonal matrix with entries (1-t²)/(1+t²), +/-2t/(1+t²), taking t to be the third input. The obstruction comes from universal integrality, not from lack of rational orthogonal parameterizations.

## 3. Two exact denominator checks

(A) For a fixed pair of integer allowed roots u,v with n-u²-v²>=0, allowing rational rather than integer free coordinates cannot enlarge the set of represented integers. If m=n-u²-v²=x²+y² for rational x,y, choose a common positive denominator D. Then D²m is a sum of two integer squares, so for every inert prime p its p-adic valuation is even (the standard two-square criterion). Since v_p(D²m)=2v_p(D)+v_p(m), all inert valuations of positive m are even. The converse part of the same criterion gives nonnegative integer free coordinates. Treat m=0 separately. Thus rational free-coordinate parameterization with the actual integer smooth roots still has to solve precisely the original two-square obstruction. This does not treat rational smooth roots with negative exponents.

(B) Suppose a known exact Sun representation of D²n is to be descended simply by dividing all four coordinates by a positive integer D. Integrality of the output requires D dividing both positive restricted roots. Their gcd is exactly 2^min(a,c); hence D must be a power of two. If the divisibility holds, the divided restricted roots remain allowed and the output is an exact representation of n. But for an arbitrary odd denominator factor, this scalar descent is impossible regardless of the free coordinates. This is a restriction on dividing an already smooth integral witness, not on intermediate witnesses with extra prime factors that cancel on division. Allowing those factors changes the problem: after cancellation, both target roots must still be smooth and the remaining target residual must satisfy the two-square criterion.

## 4. Assessment of the remaining variable route

The following distinctions matter:
- Fixed polynomial or universally integral rational fixed norm-change maps reduce to the linear similarity class. Those maps cannot support universal fixed-menu descent beyond four-adic scaling.
- Rational free coordinates for fixed integer smooth roots do not remove the local inert-prime obstruction.
- Clearing a denominator in an already smooth witness and dividing all roots back only allows powers of two.
- Quaternion multiplication or rational orthogonal transformations with input-dependent denominators can still move among rational norm representations, but integrality and the two target smooth-coordinate restrictions are not supplied by the norm identity. Existence of an arbitrary rational similarity between two known equal-norm rational vectors is not a construction of the unknown target witness.
- Auxiliary multipliers depending on the source, or maps integral on selected subfamilies, remain mathematically possible; the preceding results do not classify them. No explicit descent identity with a well-founded reduction, guaranteed smooth target roots and guaranteed integer free coordinates has emerged in the investigated branches.

The next checkpoint should compare the actual remaining proof obligations (pointwise uniform signed-tail/private-prime estimate, unconditional profinite positivity, or a genuinely new adaptive integral identity) against the prior literature and the campaign's proved restrictions. A new proof idea is a valid reason to continue; lack of a concrete route is a reason to park this candidate with explicit reopen criteria, not a proof that the conjecture is impossible. Full Lean formalization of the rational-function lemma and independent review/novelty assessment are outstanding. No finite computation is presented as proof of the lemma.
