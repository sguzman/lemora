# M3-C — Quantitative periodic approximation and cylinder coverage

2026-11-28 UTC. Follow PERIODIC_APPROXIMATION.md; same separated shift box and limiting profinite function F. This is a draft consequence of the established weighted correlation reduction, not a novelty claim or a density-one proof.

## 1. Direct quantitative Fourier tail

Write q'=q/3^v3(q), H(q)=ord_{q'}(9), with H=1 if q'=1. This definition now applies to ALL q, including even q. In the limiting residue law of 9^b modulo q the 3-primary component is zero and the q'-component is uniform on a cyclic subgroup of size H(q). The distribution mu_q of 9^b+25^d is its convolution with the limiting law of 25^d; the exponent box is Cartesian, so the two laws are independent for this FIXED modulus. Consequently every atom of mu_q is <=1/H(q). In particular Parseval on Z/q gives
sum_{a mod q}|mu_hat(a/q)|² = q sum_t mu_q(t)² <= q/H(q).
The Fourier coefficient of F at the reduced character a/q equals the compatible coefficient of F_q. From the Gauss calculation its squared modulus is pi² w(q)|mu_hat(a/q)|², with w(q)<=4/q². Conditional expectation onto modulus Q removes exactly the characters whose reduced denominator does not divide Q. Thus
||F-F_Q||_2² <= 4pi² sum_{q not dividing Q} 1/(q H(q)).
For Q=D! every q<=D divides Q.

For a real Y>=2, the sum of reciprocals of integers m coprime to 3 with ord_m(9)<=Y is <= sum_{m|P_Y}1/m, P_Y=product_{1<=j<=floor Y}(9^j-1). Since log P_Y=O(Y²), Mertens' bound gives O(log(Y+2)). (Bound the divisor sum by product_{p|P_Y}(1-1/p)^(-1); split at log P_Y and use Mertens below, log P_Y/log log P_Y as an upper bound for the number of larger prime factors.) By partial summation or dyadic decomposition,
sum_{m coprime to 3, ord_m(9)>Y} 1/(m ord_m(9)) = O(log(Y+2)/Y).
For m>D^(1/2), ord_m(9)>=(log(m+1))/log 9, so this part of the tail for q=3^j m is O(log log D/log D) after summing 3^-j. For 3^j>sqrt D, the entire convergent m-series is multiplied by O(D^-1/2). Every q>D belongs to at least one of these two cases. We obtain, for D>=3,
||F-F_{D!}||_2² = O(log log(D+3)/log D).
Constants here are absolute for the chosen fixed bases; no explicit numerical value computed. The periodic approximation theorem identifies this with the inner N→infinity mean-square error against W_N, so this is a quantitative bound in the same iterated-limit order, not an effective uniform finite-N error.

## 2. Positive density in compatible arithmetic cylinders

Take M divisible by 8 with no repeated inert prime p>3 simultaneously Wieferich to 3 and 5, and any t modulo M with t=7 mod8. Claim F_M(t)>0 for the single separated shift family, not merely for the union of parity branches.

Repeat the increasing-prime induction from SIMULTANEOUS_LOCAL.md with a=c=0. Initialize b,d sufficiently large positive multiples of phi(2^h), h=v2(M), to make 9^b=0 mod 3^e and 25^d=0 mod 5^e when needed, and beyond the finite transients of powers of these bases mod M. The normalized 2-primary residual t-2 is 5 mod8, a sum of two squares mod 2^h (one root 2, lift an odd square root of t-6=1 mod8). Later exponent changes preserve this condition. At repeated inert primes use the principal-unit lifting of the previous theorem, choosing base 25 at p=3. Split primes and exponent-one primes require no adjustment. Ordinary CRT gives rho_M(t-9^b-25^d)>0. Because b,d lie on their eventual periodic orbits, this particular shift residue occurs with positive probability under mu_M. Hence F_M(t)>0.

In fact on the cylinder E={n=t mod M} the limiting first weighted moment is
lim_N (1/N) sum_{n<=N,n=t mod M} W_N(n) = F_M(t)/M >0.
The global weighted second moment tends to L<infinity. Cauchy–Schwarz yields
liminf_N (1/N) #{n<=N,n=t mod M,W_N(n)>0} >= F_M(t)^2/(M² L)>0.
The same lower bound holds for actual Sun-representable integers. More generally a positive fraction in this class has W_N(n)>=F_M(t)/2 by the same threshold argument (the constant then loses a factor 4). This means total signed ordered witnesses summed over the distinct shifts are Omega(log² N); it does NOT count distinct shift choices at that rate.

Equivalently every such cylinder has positive Haar mass where F>0. If there are no simultaneous Wieferich exceptions, every open cylinder within n=7 mod8 has this property. Even then it need not imply almost-everywhere positivity, since a closed nowhere-dense zero set can have positive measure. No assertion of absence of exceptional primes.

## 3. Remaining lower-tail objective

The approximation bound and Chebyshev give, for fixed D>=8 and eta>0,
upper absolute density of Sun exceptions on 7 mod8 <= P(t=7 mod8, F_{D!}(t)<=eta) + O(log log(D+3)/(eta² log D)).
This isolates a concrete sufficient condition: find eta_D tending to zero slowly enough that the error tends to zero, and show the finite local lower-tail probability tends to zero. Merely proving every F_{D!}(t)>0 is not enough: a uniform minimum derived from the orbit periods is much smaller than the Fourier error scale. A viable proof must control typical conditional local densities, not multiply independent exponent probabilities across primes. Next study conditional local factors with prime-by-prime exponent restrictions and a logarithmic martingale/lower-tail criterion; no claim that it is satisfied yet.

Two supporting finite Fourier/orbit checks added; full analytic formalization and novelty review outstanding. Prior analytic manuscript compilation and 19-test CI passed; latest runs checked separately in STATE.md.
