# M3-C — Three-exponent analytic extension and exceptional-prime audit

2026-11-28 UTC. Extends CONDITIONAL_DENSITY_ONE.md. All density statements here have explicit arithmetic hypotheses where stated. No full prize solution or novelty claim.

## 1. Source audit: finite search is not an infinite theorem

F. G. Dorais and D. Klyve, A Wieferich Prime Search up to 6.7 x 10^15, J. Integer Sequences 14 (2011), Article 11.9.2, https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.pdf , section 4.1 (page 7), reports searching bases 3,5,7 to the common bound approximately 9.7 x 10^14 and finding no new solutions. The earlier base-3 solutions are 11 and 1006003 (also recorded in the paper's discussion/table 5, with the small solution omitted from the near-miss table by its format). Independently evaluated modular powers in current turn: at p=11,1006003 base 3 is Wieferich, base 5 is not. The paper reports a base-2 search through 6.7 x 10^15. This provides published finite computational evidence of no simultaneous 3/5 exceptions through the stated common range; it is not an independent replay of the large search. Exact search bound is the product of primes through 29 times 150000; use that product rather than treating rounded 9.7 x 10^14 as an exact endpoint. No claim to the current world record.

Targeted literature search found no theorem proving either absence or reciprocal summability of the fixed-base simultaneous Wieferich primes needed here. E.g. R. Murty and collaborators, The abc conjecture and non-Wieferich primes in arithmetic progressions, https://mast.queensu.ca/~murty/Wieferich.pdf, introduction, describes the difficulty even for one base. That is not a proof that our specific hypothesis is unsolved, and the search is not exhaustive. Do not substitute the reciprocal Wieferich-pair notion (p^q and q^p) for simultaneous fixed bases. No heuristic independence of Fermat quotients is used.

## 2. Collision-free three-dimensional boxes

For r in {1,2,3,5,6} modulo 8 put C_r=4 for r=1,5 and C_r=1 for r=2,3,6. Use shifts

s = 4^a 9^b + C_r 25^d,

with a in [ceil(log N/(3 log 4)), floor(5 log N/(12 log 4))], b in [0,floor(log N/(12 log 9))], d in [0,floor(log N/(6 log 25))]. All interval lengths are asymptotic to positive constants times log N. For large N each first term is divisible by 4^a_min >=N^(1/3) and at most N^(1/2), and the second term at most 4 N^(1/6). Distinct first terms differ by at least 4^a_min; equality of first terms forces equality of (a,b) by unique factorization, and equality of remaining terms forces equality of d. Thus K asymptotic to a positive constant times log^3 N distinct shifts, all O(sqrt N). Every shift is allowed: the second root is 5^d or 2*5^d. For sufficiently large N, a>=2, hence s=C_r mod8. The residual r-C_r modulo 8 is respectively 5,1,2,1,5 for r=1,2,3,5,6. Each has two-adic density 2 independent of finer digits: for odd residual 1 or5 mod8, one even root has specified parity modulo 4 and the other odd; for residual 2 mod8 both roots odd. Counting mod 2^h for h>=3 by the standard four odd square roots of each 1 mod8 residue yields rho_{2^h}(t)=2*2^h. Direct finite checks for 3<=h<=7 confirm this.

For r=7 retain the original separated two-dimensional box s=9^b+25^d, K~log² N, s=2 mod8, residual 5 mod8.

## 3. All previous analytic estimates extend

For any fixed modulus q, the limiting shift law is that of independent profinite exponents a,b,d (for r=7 omit a). Each power has its eventual periodic law, zero in its nonunit primary component. For fixed a,d and s, the congruence 4^a9^b=s-C_r25^d mod q' for q'=q/3^v3(q), with q odd, has at most ceil(L_b/H(q)) solutions in b, H(q)=ord_{q'}(9), since 4 is a unit there. This is exactly the earlier divisor-tail estimate after averaging over all a,d. The unconditional shift law modulo odd q has maximum atom <=1/H(q), by conditioning on a,d and using the uniform 9-power orbit. No claim of this atom bound at even q is needed for the extension; the 2-adic factor can be truncated uniformly as before, or the independent 4^a law is eventually zero there. The off-diagonal differences remain O(sqrt N), the Chamizo error remains o(1) after averaging, and the diagonal O(log N/K) is even smaller. Thus the weighted second-moment match and periodic approximation follow word for word with these odd-divisor and 2-adic controls. In particular the exceptional-density transfer holds for each r.

On each progression the two-adic density is 2, so the prime filtration and local likelihood formulas are unchanged. At any odd prime p>5, a nonzero Fermat quotient for any one of 2,3,5 permits uniform principal-unit lifting: vary the p-primary component of the corresponding profinite exponent a,b,d, with base 4,9,25 respectively; its other factors in the shift term are units. Earlier prime conditions depend only on exponent components at primes smaller than p. Squaring a base does not change whether its Fermat quotient vanishes at odd p. At p=3, base 25 works, and split primes never have zero or severe drops. The posterior collision and second-likelihood bounds use the same prior order H_p=ord_p(9), by conditioning on the other independent exponents. All bounds in CONDITIONAL_DENSITY_ONE.md therefore apply. The exceptional inert set for r!=7 is E_3={p>3: p=3 mod4, p Wieferich to all of 2,3,5}, whereas for r=7 it is E_2={p>3: p=3 mod4, p Wieferich to both 3,5}. Necessarily E_3 subset E_2.

## 4. Consequences for the complete integer domain

If E_3 is empty, almost every integer in each of the five primitive classes r!=7 satisfies the exact Sun predicate. By multiplying the representation by powers of four, this implies lower natural density at least 5/6 among ALL positive integers: for each j>=0 the five disjoint classes n=4^j m with m in these primitive residues contribute density 5/(8*4^j). Sum over finitely many j, then send the cutoff to infinity. This does not cover all n=7 mod8 cores. If E_2 is empty, the analogous result for all six primitive classes gives density one on all integers. Both absence hypotheses remain unproved.

More generally suppose S_i=sum_{p in E_i}1/p converges for i=2,3 (S_2 finite implies S_3 finite). In each progression, surviving extinction has measure zero by the previous theorem. A first finite extinction is possible only at an exceptional inert prime; its conditional probability is at most 1/p, by the posterior-residue bound for large drops. Thus relative upper density of exceptions is <=min(1,S_i) on the corresponding primitive progression. Applying scaling and bounding the unprocessed 4-adic tail by 4^(-J) gives the full upper-density bound

(5 min(1,S_3) + min(1,S_2))/6.

In particular a merely convergent reciprocal sum does not guarantee zero exceptional density. These are conditional consequences and not pointwise statements.

## 5. Next viable branches

The third exponent cannot vary freely on primitive r=7: the parity constraint forces a,c in {(0,0),(1,0),(0,1)}. Mixing those three families does not introduce a fresh p-primary exponent component for base 4. Thus the most difficult class still requires a different way to handle simultaneous 3/5 exceptions, or a stronger analytic estimate independent of their distribution. The new density bounds do not produce any effective universal finite threshold. Next investigate using multiple shift distributions and positivity comparisons at exceptional primes; if no concrete bypass survives, audit the remaining uniform pointwise analytic gap and assess campaign depth. No arbitrary repetition of finite scans. Full independent review, Lean formalization and novelty verification remain outstanding.
