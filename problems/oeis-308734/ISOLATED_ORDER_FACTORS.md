# M3-C — Isolated order factors bypass exceptional inert primes

2026-11-28 UTC. Refines the hardest primitive progression 7 mod8 and its original two-exponent shift family s=9^b+25^d. This is an unconditional bound at a specified class of primes, NOT a proof of the distribution of the remaining exceptional primes or of density one.

## 1. Isolated order factor

Let p>5 be inert (p=3 mod4). Call an odd prime r<p isolated for p if:
- v_r(ord_p(9))=v_r(ord_p(25))=1;
- for every odd prime q<p other than r, r does not divide the multiplicative order modulo q of either of the bases 9,25 that is a unit at q.

These conditions refer to orders of the bases, not to conjectural primitive roots. A sufficient condition for the second item is that no earlier prime q<p is 1 mod r. For example every safe prime p=2r+1 with r odd prime and p>5 satisfies the conditions: the nonidentity squares 9 and 25 have order r modulo p (p=7,11 included), and no earlier odd prime is 1 mod r. The result below applies whether or not p is Wieferich for either base.

## 2. A finite exponential-line lemma

Let g,h in F_p have order r, and let A,B be nonzero squares. For any affine line (u,v)=(u0,v0)+j(e,f) in F_r² with (e,f) nonzero, consider A g^u+B h^v, j in F_r. Every value is attained at most M_r=floor((1+sqrt(4r-3))/2) times.

Absorb the initial point into A,B, which stay squares. Write the function A G^j+B H^j, where G=g^e,H=h^f. If exactly one of G,H is 1, the function is injective. If G=H!=1, it is injective because A+B!=0 (as -1 is nonsquare in F_p). Otherwise G,H are distinct and nonidentity. For a fixed target t, let J be the set of parameters attaining it. For each nonzero difference k modulo r, a pair j,j+k in J satisfies a two-by-two linear system for A G^j and B H^j, with coefficient rows (1,1) and (G^k,H^k). Its determinant is nonzero since G/H has prime order r. Hence there is at most one such j for every k. Consequently |J|(|J|-1)<=r-1, proving the bound. In particular M_r/r<=2/3 for r>=3, and M_r/r=O(r^-1/2).

## 3. Posterior law on exponent lines

Use the independent Haar-profinite exponents b,d of POSTERIOR_COLLISIONS.md. Fix a reference history of earlier n_q for which the previous mass z_<p>0. Condition the prior exponents on all primary components except their r-primary components. The earlier likelihood factors for q!=r depend on no r-primary exponent component: unit powers modulo q^k have order with prime divisors among q and the prime divisors of their order modulo q, while nonunit powers have their fixed zero eventual component. This uses the isolation hypothesis exactly.

At q=r at least one of the bases is a unit. For each unit base its local power with the other primary components fixed has the form C times a principal unit raised to the r-adic exponent, with C a fixed unit. This follows from the decomposition of Z_r^* into roots of unity of order dividing r-1 and principal units. For a unit base B the exact principal-unit depth is v_r(B^(r-1)-1), a finite positive integer because B>1. Let k be the smaller depth among the unit bases. Modulo r^(k+1) the sum of the two local powers is a constant plus r^k times a nonzero linear form in the first r-adic digits b0,d0 (a nonunit term is simply zero). The coefficient of at least one first digit is nonzero.

After those digits are fixed, integrating the higher digits of a minimal-depth exponent makes its term uniform on its coset modulo r^(k+1); the other term stays constant modulo r^(k+1) under its higher-digit changes. Thus the averaged earlier likelihood at r depends on (b0,d0) only through that linear form. The assertion also holds if r is split and its local density is unbounded: use nonnegative integration, and disregard the null set of conditioning variables where an integral is infinite, since the overall likelihood integral is finite almost surely. Conditional on a value of the linear form having positive weight, the posterior first-digit pair is uniform on the corresponding affine line of size r. The earlier factors for q!=r have no effect on this conditional uniformity.

Modulo p, given the other primary exponent components, the shift is A g^b0+B h^d0 for nonzero squares A,B and elements g,h of order r, since both multiplicative orders at p have exact r-valuation one. The finite lemma gives a maximum atom M_r/r on every conditional line. Mixtures preserve an upper atom bound, so the actual posterior residue law satisfies

max_t alpha_p(t)<=M_r/r.

No conditional independence across earlier n_q is asserted; all prior likelihoods were explicitly accounted for.

## 4. Consequences for the extinction alternative

At an inert p, unmatched mod-p residues give local density 1+1/p. Therefore for an isolated-factor prime, on every positive previous-mass history (outside the null set noted above),

R_p >= (1+1/p)(1-M_r/r) >= 1/3.

There can be no finite extinction or severe drop R_p<1/p there, even if the principal-unit condition at p fails. Also the posterior collision probability C_{p,1}<=M_r/r, giving relative variance O(1/(p sqrt r)) by the all-prime variance estimate. Thus in the conditional density-one argument the exceptional set E2 may be replaced by the subset E2* of simultaneous base-3/base-5 Wieferich inert primes with NO isolated order factor. If E2* is empty, the earlier proof gives relative-density-one existence on 7 mod8. If its reciprocal sum converges, the earlier bound on finite extinction and surviving extinction uses only E2*. Neither condition is proved. Safe primes alone do not provide a general bypass, and the broader isolation criterion is not known to cover all simultaneous Wieferich primes. No assertion of a prime-distribution theorem.

The finite line lemma is tested by enumeration on safe-prime examples; it is not a test of the infinite-prime posterior argument. Next investigate non-isolated order factors, particularly the effect of the intervening primes q with r dividing an order. A quantitative bound on their likelihood distortion, or a genuinely uniform pointwise estimate for the original shifts, would be a meaningful remaining direction. No new candidate is activated. Full formalization and novelty review outstanding.
