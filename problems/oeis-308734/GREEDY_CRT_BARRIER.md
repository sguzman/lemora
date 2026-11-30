# M3-D — Greedy CRT sieve strengthens the exponent-size obstruction

2026-11-28 UTC. This is a necessary exponent-growth bound along an infinite sequence, not a counterexample to Sun A308734. It improves the earlier one-prime-per-shift construction in PRIMITIVE_AND_LINEAR.md. No novelty claim.

## Theorem (draft proof)

There exists an unbounded sequence of positive integers n=7 mod 8 such that every Sun representation of n, if one exists, has

max(b,d) >= c sqrt(log n)/(log log n)^(1/4)

for an absolute c>0 and all sufficiently large members of the sequence. In particular the larger restricted root is at least exp(c' sqrt(log n)/(log log n)^(1/4)). This strengthens the previous sqrt(log n/log log n) necessary exponent lower bound. Neither bound exceeds the permissible O(log n) exponent range.

## Proof

Let E>=3 and S_E be the distinct shifts 4^a9^b+4^c25^d with (a,c) in {(0,0),(1,0),(0,1)} and 0<=b,d<=E. The cardinality K<=3(E+1)^2 and max S_E<=8*25^E. The parity restriction is necessary for n=7 mod8, as in PRIMITIVE_AND_LINEAR.md.

For each prime p<=E with p=3 mod4, process the as-yet-uncovered set T of shifts. For each fixed s in T, exactly p-1 of the p² residues n modulo p² have v_p(n-s)=1 (they are n=s+jp modulo p² with 1<=j<p). Averaging the number of covered shifts over all p² choices of n shows there exists a residue a_p which covers at least |T|(p-1)/p² of the remaining shifts. Fix that residue and remove those shifts. Greedy choices at different primes need not be independent; CRT will make them compatible.

After processing all such primes, the remaining count U satisfies
U <= K product_{p<=E,p=3 mod4}(1-1/p+1/p²)
  <= C K / sqrt(log E).
Indeed (1-1/p+1/p²)/(1-1/p)=1+1/(p(p-1)), and the product of these ratios is bounded by convergence of sum_p 1/(p(p-1)). The classical Mertens product theorem in the fixed progression 3 mod4 gives product(1-1/p)=O(1/sqrt(log E)). Reference: K. S. Williams, Mertens' theorem for arithmetic progressions, J. Number Theory 6 (1974), 353–359, DOI 10.1016/0022-314X(74)90032-8; indexed statement checked, not independently re-proved. The fixed-modulus prime number theorem and Chebyshev bound are also used below.

Assign a distinct inert prime p_s>E to each of the U survivors. The prime number theorem for modulus four ensures that, for all sufficiently large E, enough inert primes exist in (E,E³] (indeed U=O(E²/sqrt(log E)), while the count in this interval is asymptotic to E³/(6 log E)). Fix n=s+p_s mod p_s². Together with n=7 mod8 and all the greedy residues, CRT gives a common residue modulo M=8 product_{p used} p². Every shift in S_E has some inert prime with residual valuation exactly one. Choose the least representative n>max S_E. It satisfies n<=max S_E+M and n→infinity because max S_E grows exponentially with E.

The logarithm of M is at most
log 8 + 2 sum_{p<=E} log p + 6 U log E
= O(E + E² sqrt(log E)).
The first sum is O(E) by Chebyshev. Therefore log n=O(E² sqrt(log E)). Every valid representation of this n must have max(b,d)>E. To invert the bound, note log n>=log(max S_E)>=E log25, hence log E=O(log log n). Then E>=c sqrt(log n)/(log log n)^(1/4), after reducing c if necessary. This proves the theorem. Distinctness of the n sequence can be ensured by taking a strictly increasing subsequence.

## General finite-menu statement and scope

For a finite shift menu T of K distinct integers and a cutoff Y>=3, the same greedy construction needs at most O(K/sqrt(log Y)) individual inert-prime constraints after the primes <=Y have been used. For the exponent menu above, the choice Y=E balances a simple small-prime product cost against the individual constraints and saves a factor sqrt(log E) in log modulus compared to assigning a separate prime to every shift. This is an adversarial construction for a bounded menu, not a claim about typical n or the full O(log n) exponent box.

The result also demonstrates why small-modulus pointwise approximations are insufficient in isolation: large primes can be assigned to the residual shifts after a large finite family of congruences has been imposed. It does NOT show that the common-cutoff character tail is necessarily negative for the full separated boxes, because the constructed n may permit exponents much larger than E. The actual uniform signed-tail question remains open.

## Next step

Explore whether a pointwise estimate using the full logarithmic exponent range is viable, including the possibility of alternative exact sieve criteria. Do not mistake this strengthened obstruction for progress on universal existence. Previous overnight Lean verification had a misplaced doc comment before set_option; moved the option before the comment without changing proof bodies. All six new declarations had printed standard axioms but the run failed overall; corrected CI pending. The greedy averaging and finite CRT certificate are covered by new finite regression tests; asymptotic proof not formalized. No independent novelty audit or prize claim.
