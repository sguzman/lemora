# M2-A — Third-base lifting and exponent budget

2026-11-28 UTC. Refines SIMULTANEOUS_LOCAL.md. These are restricted local results and standard elementary lifting ingredients, not a novelty claim or a global proof.

## Preserve one freely adjustable base-2 exponent

Write M=2^h m with m odd. If n is zero modulo 2^h, choose both a,c>=h (and if h=0 no restriction). Otherwise take a positive representative of n modulo 2^h, write it as 4^j r where r is not divisible by 4, and put H=h-2j. If H<=2 and r=3 mod4, choose the lift r=3 mod8. All conditions below are on r modulo the relevant power of 2; when H<3 choose a compatible lift. Scale the four roots by 2^j after solving the reduced 2-primary congruence.

* For r=1 mod4, choose a-j,c-j both at least H. The normalized remainder is 1 mod4.
* For r=2 mod4, choose a-j>=H and c=j. The normalized remainder is 1 mod4.
* For r=3 mod8, choose a-j>=max(H,2), c=j. The normalized remainder is 2 mod8, hence a sum of two odd squares modulo every power of 2: choose one root 1, and lift a square root of remainder minus 1 (which is 1 mod8).
* For r=7 mod8 with H>=3, take a=c=j, so normalized remainder is 5 mod8. In this case no 2-exponent is freely adjustable to arbitrarily large values: if either normalized restricted root is 0 mod8, the remaining three squares cannot sum to 7 mod8 (each is 0,1,4). This is an actual parity obstruction, not a failure of the lifting implementation.

Choose b,d positive multiples of phi(2^h), initially at least e_3,e_5 respectively (missing exponents taken as zero), so 9^b vanishes modulo 3^e3 and 25^d modulo 5^e5. This also repairs a detail in the earlier induction: 25 need not be a unit at the split prime 5, but can be kept zero there from the beginning (or simply omit the unconstrained split prime from the preservation list). The 2-primary shift conditions above are unaffected by b,d. In the first three cases a may be increased without changing the 2-primary congruence because 4^a is already zero mod 2^h; for n=0 the same is true. The c exponent stays fixed.

## Refined theorem

Let a prime be triple-exceptional if p>3, p=3 mod4, and 2^(p-1),3^(p-1),5^(p-1) are all 1 mod p². If the 2-primary condition admits the freely adjustable a just described, every residue n has simultaneous local representation modulo M provided no triple-exceptional prime divides M to power >=2. For the remaining primitive 7 mod8 case retain the earlier two-base sufficient condition.

Proof: follow increasing-prime induction from SIMULTANEOUS_LOCAL.md. At any repeated inert prime p>3, if either 9 or 25 has nonzero Fermat quotient, vary b or d as before. Otherwise the third-base hypothesis gives 4^(p-1)!=1 mod p²; vary a in the term 4^a9^b (coefficient 9^b is a unit at p>3). Increasing a by Jt, J=L(p-1), preserves previous odd-primary residues since 4 is a unit there and preserves the 2-primary zero term. Its powers generate all principal units mod p^e, and the same ratio argument makes the remainder zero when it is not already a unit. At p=3 vary d, not a; split primes and exponent-one primes require no adjustment. Final CRT on unrestricted roots completes the proof. No claim that triple-exceptional primes do not exist.

## Explicit but weak size bound

For any locally represented residue modulo M, each exponent can be replaced by a representative in an interval of length phi(M) above a suitable nonunit-vanishing threshold, or kept unchanged if below the threshold. Indeed for base B=4,9,25, let T be the largest valuation exponent of a prime factor of M dividing B (zero if none). For an exponent >=T all nonunit components of B^e are zero; on unit components exponents can be reduced modulo phi(M) by Euler. Thus each exponent can be made <= max(h,e3,e5)+phi(M)-1 (M=1 handled directly). This does not depend on how large an exponent the induction initially chose. It bounds restricted square roots by exp(O(M+log M)), not by sqrt(n).

In a sieve of bad primes <=Y, enforcing absence of odd valuations via residues modulo sufficiently high powers of each prime quickly makes M exponentially large in Y. The bound above is only a worst-case upper bound; it is not a lower bound on the minimum required exponents. It cannot justify using these local witnesses as integer witnesses. Moreover mod p² alone rules out valuation 1 but not 3,5,..., and no finite sieve suffices by itself. A global route requires radically sharper short-exponent coverage and control of unsieved primes, or a different structural identity. No known argument here supplies either.

## Next concrete branches

1. Investigate short-exponent avoidance using small-prime order constraints and covering density, without increasing arbitrary finite modulus scan ranges. A quantitative finite obstruction or uniform short-window statement is the goal, not another local coverage count.
2. Analyze multiplicative transformations via Euler four-square identity: classify which linear/quaternion transformations preserve restricted roots and whether they give a genuine induction beyond scaling by four.
3. Keep analytic sparse shifts as a separate branch; compare attainable estimates with the uniform theorem actually needed.

Added exact Rust regression controls for the parity flexibility and canonical exponent bound. These are finite supporting checks only. Full Lean formalization of local lifting and novelty remain open.
