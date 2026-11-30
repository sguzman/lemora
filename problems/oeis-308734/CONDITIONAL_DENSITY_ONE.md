# M3-C — Prime-gap-in-scale argument and conditional density one

2026-11-28 UTC. Strengthens POLYNOMIAL_COLLAPSE.md. "Gap" below means a multiplicative interval of prime sizes with no large likelihood drops, NOT an interval without primes. All arguments use the previously established weighted L² transfer to integers and the all-prime collision bound. No novelty claim; full analytic proof not kernel-checked.

## Results

On the reference Haar probability space conditioned on n=7 mod8, write z_<p=Z_<p/(2pi), z_inf=F/(2pi), as before. Almost surely:

1. If z_inf=0 and every finite update is positive, then for EVERY fixed C>0, eventually z_<p<p^-C. Thus extinction without a finite zero requires super-polynomial decay, not merely the previous subsequential polynomial collapse.
2. Such an extinction path must have infinitely many updates R_p<1/p at exceptional inert primes p>3 simultaneously Wieferich to bases 3 and 5.
3. If the reciprocal sum of those exceptional inert primes is finite, almost every path with all finite updates positive has z_inf>0. If there are no such primes, almost every n=7 mod8 satisfies F(n)>0, and Sun's conjecture holds for a relative-density-one subset of that progression. More generally under the reciprocal-summability hypothesis the upper absolute density of Sun exceptions in the progression is bounded by the Haar mass of finite-update extinction (with the measure normalized to the progression, divide by eight). We do NOT establish the prime-distribution hypothesis, exclude finite zeros at exceptional primes, or obtain universal existence.

## 1. Conditional absolute tail

For any X>=3 and Y>=1, the primes q in [X,2X) with H_q=ord_q(9)<=Y divide product_{1<=j<=floor Y}(9^j-1). Its logarithm is O(Y²). Hence the number of such primes is O(Y²/log X). Use dyadic order bins up to sqrt X; their total contribution to sum 1/H_q is O(sqrt X/log X). For H_q>sqrt X, the ordinary prime counting upper bound O(X/log X) gives the same bound. It follows that

sum_{q>=p, q prime} log(q+1)/(q H_q) = O(p^-1/2)  (p>=5),

by summing dyadic prime-size intervals. This improves the earlier unweighted small-order exceptional-set estimate for the particular tail needed here.

For the reference filtration G_<p of complete odd-prime coordinates, the second-likelihood identity in POLYNOMIAL_COLLAPSE.md gives
E[A_<q | G_<p] = A_<p product_{p<=r<q, r prime}(1+1/r)
<= C A_<p log(q+1)/log(p+1).
The inequality is the Mertens product estimate with absolute constants. The exact relative variance bound and the posterior Cauchy bound give, also on zero paths by absorption,
E[(z_<=q-z_<q)^2 | G_<q] <= 2 A_<q/(q H_q)
for q>=5. Orthogonality of the martingale increments and L² convergence yield the conditional absolute variance tail
E[(z_inf-z_<p)^2 | G_<p] <= C A_<p/[sqrt(p) log(p+1)].
One may obtain it first for a finite terminal prime, then pass by L² convergence (the squared difference converges in L¹).

Let E={z_inf=0}. On paths in E, conditional probabilities P(E|G_<p) tend to 1 by the martingale convergence theorem. Whenever z_<p>0, conditional Chebyshev implies
P(E|G_<p) <= C A_<p/[z_<p² sqrt(p) log(p+1)].
Since A_<p=O_n(log p) almost surely, on E with no finite zero, eventually z_<p=O_n(p^-1/4). In particular z_<p<p^-epsilon eventually for every fixed 0<epsilon<1/4. This is an eventual upper bound, not just a limsup exponent.

## 2. Uniform probability of a quiet multiplicative interval

For this argument define R_q=1 on paths where the preceding mass is already zero; elsewhere R_q is the exact posterior ratio. At every split odd prime R_q>=1-1/q. At every inert prime, without a principal-unit assumption, let alpha(t) be the posterior shift law mod q. Unit residuals give
R_q(n_q)>=(1+1/q)(1-alpha(n_q mod q)).
Thus R_q<1/2 requires alpha(n_q mod q)>1/2, possible on at most one residue. Conditional reference probability of R_q<1/2 is <=1/q. Also for R_q>=1/2,
(-log R_q)_+ <= 2(1-R_q)_+.
At inert primes (1-R_q)_+<=alpha(n_q mod q), since (1+1/q)alpha-1/q<=alpha. At split primes (1-R_q)_+<=1/q. Hence the conditional mean of the nonnegative small-loss variable (-log R_q)_+ 1_{R_q>=1/2} is <=2/q.

Fix a real A>1. Start immediately before a prime p>=5, and process all primes q in [p,p^A]. Let p' be the first prime strictly above p^A. By successive conditional probabilities, the probability given G_<p of no R_q<1/2 in this block is at least product_{p<=q<=p^A}(1-1/q)>=c_A>0 for all sufficiently large p, by Mertens. The conditional expected sum of small-loss variables is <=2 sum_{p<=q<=p^A}1/q<=C_A, again uniformly. By Markov and subtraction, choosing a finite B_A>=2C_A/c_A gives conditional probability at least c_A/2 of both no large drops and total small loss <=B_A. On that event z_<p'>=exp(-B_A) z_<p. This reasoning is valid even at exceptional primes; it uses no independence of the posterior.

Fix epsilon=1/8, for example, and an integer C>=1. Let E_m be the event that z_<q<q^-epsilon for every prime q>=m and all finite updates are positive. On E_m, conditional probabilities P(E_m|G_<p) tend to 1. Suppose at arbitrarily large p>=m on E_m we had z_<p>=p^-C. Choose A>C/epsilon. The quiet-block event just constructed has conditional probability at least c_A/2 and would imply
z_<p'>=exp(-B_A)p^-C>(p')^-epsilon
for all sufficiently large p, since p'>p^A. It is disjoint from E_m. Hence at those starting primes P(E_m|G_<p)<=1-c_A/2, a contradiction to its almost sure convergence to 1. Therefore on E_m, eventually z_<p<p^-C. Union over m and intersection over integer C gives result 1, using section 1 to place all surviving extinction paths in some E_m.

## 3. Truncated logarithmic loss rules out ordinary collapse

At each odd prime define T_q=min{(-log R_q)_+,log q}, using T_q=log q for R_q=0 and R_q=1 on paths already extinct. By section 2,
E[T_q|G_<q] <= 2/q + (log q)/q.
The standard prime sum estimates give E[sum_{q<p} T_q]=O(log p). Fatou's lemma applied to the nonnegative normalized sums along primes gives liminf_p sum_{q<p} T_q/log p < infinity almost surely.

If every finite update is positive and only finitely many R_q<1/q occur, the sum of actual negative logarithmic losses differs from the sum of truncated losses by a finite path-dependent constant. Since -log z_<p <= sum_{q<p} (-log R_q)_+ (positive logarithmic gains only help), liminf_p (-log z_<p)/log p is finite. This contradicts result 1 on any surviving extinction path. At split primes R_q>=1-1/q>=1/q; at good inert primes R_q>=1/q by the earlier exact principal-unit update. Thus infinitely many severe drops R_q<1/q on any surviving extinction path must occur at exceptional inert primes. This proves result 2.

The conditional probability of a severe drop at such a prime is <=1/q (section 2, since q>=3). If the deterministic reciprocal sum over exceptional inert primes converges, the first Borel–Cantelli lemma shows there are almost surely only finitely many severe drops. Result 3 follows from result 2 and the earlier one-sided weighted-zero transfer. If there are no exceptional inert primes, finite zeros are impossible as well. If only finitely many exist, finite extinction can occur only at those primes; all other paths have a positive limit almost surely.

## Remaining work

This is a meaningful conditional almost-all theorem for the hardest parity progression, but not an unconditional density-one theorem. A distribution theorem for simultaneous Wieferich primes, a way to bypass them by a different shift law, or a comparison that rules out severe drops despite divergent reciprocal sum would remove the infinite-extinction obstruction. Finite zeros require separate compatibility. No known proof of the needed reciprocal-summability hypothesis has been established in this campaign. Even unconditional density one would leave pointwise exceptions. Next investigate a shift family with an independently adjustable 2-exponent where parity allows, and use the alternative 7 mod8 parity branches or exponent law comparisons to handle bad primes. Also audit whether a stronger uniform arithmetic input is known; do not assume it. Full independent proof review and novelty assessment remain outstanding. Prior corrected Rust verifier passed; no new finite test is offered as a validation of this infinite-prime theorem.
