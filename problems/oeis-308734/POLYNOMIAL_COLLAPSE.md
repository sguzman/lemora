# M3-C — All-prime collision bound and polynomial-collapse alternative

2026-11-28 UTC. Refines POSTERIOR_COLLISIONS.md. No assumption of nonexistence of simultaneous Wieferich primes. The conclusion is a dichotomy for the limiting density, not an almost-everywhere positivity theorem.

## 1. Relative variance at every odd prime

Use the same reference Haar measure on n=7 mod8, common profinite exponents with prior probability lambda_0, and posterior lambda obtained from earlier odd-prime likelihoods. Let z_<p=Z_<p/(2pi), normalized to start at 1. On paths with z_<p>0 the next ratio is R_p(n_p)=integral l_p(n_p-s_p) d lambda. This holds for all odd primes, regardless of whether either base generates the principal units. For k>=1 define C_{p,k}=sum_{t mod p^k} lambda{s=t mod p^k}²; put C_{p,0}=1.

The local density l_p is in L²(Z_p), and at a character of reduced denominator p^k its Fourier coefficient has squared absolute value p^-2k by the quadratic Gauss sum calculation. (For k=0 the coefficient is 1.) Parseval and orthogonality of residue characters give
Var(R_p|G_<p) = sum_{k>=1} p^-2k (p^k C_{p,k}-p^(k-1) C_{p,k-1})
= (1-p^-2) sum_{k>=1} C_{p,k}/p^k - 1/p².
Every primitive-character block before telescoping is nonnegative, and C_{p,k}<=C_{p,1}<=1. Hence
0 <= Var(R_p|G_<p) <= (1+1/p) C_{p,1}/p - 1/p² <= 2 C_{p,1}/p.
The interchange is justified by absolute summability of the bounded geometric terms. At a good prime uniform lifting gives C_{p,k}=C_{p,1}/p^(k-1), reducing exactly to the previous formula. Thus summable posterior collisions suffice for summable relative variances at ALL primes. Finite updates must still be positive: at split primes l_p is bounded below by 1-1/p; at inert primes R_p is positive unless the posterior places full mass on shifts for which the difference has odd valuation. In particular at an inert prime with C_{p,1}<1 positivity is automatic, since every residue has posterior mass less than 1 and mismatches are units. Good inert primes already have the stronger positive lower bound from the prior note.

## 2. Posterior distortion controlled by a second likelihood martingale

For fixed reference coordinates already revealed write
L_<p(b,d)=product_{q<p, q odd} l_q(n_q-s_q(b,d)),
A_<p=integral L_<p² d lambda_0.
Then z_<p=integral L_<p d lambda_0. For any fixed exponent pair the next square likelihood has reference expectation
integral_{Z_p} l_p(n_p-s_p)² dn_p = 1+1/p.
This follows from the same local Fourier calculation (sum_{k>=1} phi(p^k)/p^(2k)=1/p), or the explicit valuation formulas. Tonelli therefore shows that A_<p / product_{q<p,q odd}(1+1/q) is a nonnegative mean-one martingale in the reference filtration. It converges to a finite value almost surely and its pathwise supremum is finite. By Mertens' product bound there is an almost surely finite random constant K(n) with A_<p<=K(n) log(p+1) for all odd p. This is an unconditional pathwise bound; it does not rely on z staying positive.

For p!=3 set H_p=ord_p(9). The unconditional shift law modulo p has maximum atom <=1/H_p, because 9^b is uniform on its cyclic subgroup and is independently convolved with 25^d. For the prior atom E_t={s=t mod p}, Cauchy–Schwarz gives
(lambda(E_t))² <= lambda_0(E_t) integral_{E_t} L_<p² d lambda_0 / z_<p².
Summing the partition gives the exact distortion inequality
C_{p,1} <= min(1, A_<p/(H_p z_<p²)).
Consequently on every positive path, C_{p,1}<=min(1,K(n) log(p+1)/(H_p z_<p²)). No replacing posterior with prior, and no claimed bound independent of z.

## 3. Small-order primes have finite reciprocal sum

For any fixed 0<delta<1/2, let E_delta={p!=3: ord_p(9)<p^delta}. On X<=p<2X each such prime divides P=product_{1<=j<=floor((2X)^delta)}(9^j-1). Its logarithm is O_delta(X^(2delta)); distinct primes in the interval cost at least log X each. Thus #E_delta in that interval is O_delta(X^(2delta)/log X). Summing dyadic intervals proves sum_{p in E_delta} 1/p<infinity. No Artin primitive-root conjecture or Wieferich distribution theorem is used.

## 4. Polynomial-collapse alternative

On reference-almost every path in 7 mod8, either
(i) a finite update vanishes (the first such prime must be an exceptional inert prime and have C_{p,1}=1);
(ii) F>0; or
(iii) F=0, every finite update is positive, and
limsup_{p→infinity, p prime} [-log z_<p / log p] >= 1/4.
Proof: choose 0<epsilon<1/4 and 2epsilon<delta<1/2. If z_<p>=p^-epsilon eventually on a positive path, at nonexceptional-order primes p not in E_delta the collision bound gives
C_{p,1}/p <= K(n) log(p+1) / p^(1+delta-2epsilon).
The sum converges, even over integers. The small-order primes contribute at most sum 1/p<infinity. The all-prime variance bound and the localized relative-martingale argument of POSTERIOR_COLLISIONS.md then yield a positive limiting product, so F>0. Taking a countable sequence epsilon increasing to 1/4 proves the claimed limsup if F=0 but no finite zero occurs. In fact every epsilon<1/4 has z_<p<p^-epsilon infinitely often on such paths. The conclusion concerns the normalized conditional means along the prime filtration, not a polynomial bound on the number of integer exceptions or an unconditional lower bound on z.

## Next concrete branch
The remaining possibilities are finite zeros at exceptional inert primes, and polynomial collapse of the normalized conditional means along some subsequence. The latter is strictly more specific than unrestricted martingale extinction. Investigate a lower bound or a stopping-time argument that excludes this collapse, or compare the three allowed parity families to eliminate simultaneous collapse. The second-likelihood martingale cannot by itself establish such a bound: dividing by z² near zero remains the central issue. A lower bound from a single exponent cylinder may decay too quickly. No density-one or universal claim, no novelty verification, full analytic formalization outstanding. Finite local Fourier/collision tests support the formulas only.
