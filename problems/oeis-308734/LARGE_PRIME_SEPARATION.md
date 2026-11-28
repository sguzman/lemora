# M3-D — Large-prime separation and private-prime barrier

2026-11-28 UTC. Develops the remaining pointwise covering question from POINTWISE_PARITY_SIEVE.md. This is an unconditional separation estimate for any subset of the separated boxes, and a conditional consequence for the small-prime survivors; it is NOT a universal representation theorem.

## 1. Uniform incidence and independent subset

Let B_n be any of the earlier separated boxes of K~(log n)^h distinct admissible shifts, h=2 or 3, with b-interval length L_b~log n. Its terms are O(sqrt n). Let T be an arbitrary subset of the shifts (for example the survivors of the small-prime parity sieve). Fix n large enough that all residuals are positive and <=n. For 5<Y<=n define the large-prime collision graph on T: join two distinct shifts when their residuals share a prime p>Y. Using only primes occurring to odd valuation instead also gives a subgraph. This definition includes split primes; no primality heuristic is used.

For each p>Y write H_p=ord_p(9). Since p divides 9^H_p-1, H_p>=log(p+1)/log 9. Holding every other exponent fixed, the equation s=n mod p has at most ceil(L_b/H_p) values of b. Consequently its total fiber across the full box is at most
M_p <= K(1/H_p+1/L_b) <= C K/log p,
for an absolute box-dependent constant C and p<=n. The argument is unchanged when 9^b is multiplied by 4^a, since p is odd. In particular every p>Y hits at most C K/log Y vertices of T, without assuming T has uniform exponent distribution.

Every residual <=n has at most log n/log Y distinct prime factors >Y, by comparing their product with n. Therefore the maximum graph degree is at most C K log n/(log Y)^2. Greedily choose a vertex and remove it with its neighbors until none remain. The resulting subset U has no shared prime factor >Y between any two residuals, with
|U| >= |T|/(1+C K log n/(log Y)^2).
This is uniform for all targets and all T, not an average over n. When Y=n^delta, 0<delta<1 fixed, it gives |U| >= c_delta |T|/(log n)^(h-1).

Apply this to T from the previous parity sieve, with cutoff y=c log log n, 0<c<1/2, under its explicit finite principal-unit hypotheses. The lower bound there implies that at least (log n)^(1-c/2+o(1)) shifts can be selected with pairwise disjoint supports of prime factors >n^delta, for every fixed delta (constant factors absorbed in the o(1)). The estimate does not eliminate medium primes between y and n^delta.

There is also a direct sharper description for the largest range: fix all exponents except d. The difference of any two shifts in this row has absolute value at most 4 n^(1/6). Thus for Y>4 n^(1/6) no two row residuals share a prime >Y. The largest row of T has at least |T|/product_{other exponents} L_i vertices and gives the same order of lower bound with no multiplicative-order calculation. The graph bound works at every fixed positive power, including powers below 1/6.

## 2. Exact covering alternative

If every shift of U fails the two-square condition and no residual in U has an inert prime in (y,Y] to odd valuation, then each residual must have at least two distinct inert primes >Y to odd valuation. (All small inert primes have even valuations and the odd part is 1 mod4.) The pairwise-disjoint supports force at least 2|U| distinct such primes and their product exceeds Y^(2|U|). If Y>=sqrt n this is impossible for even one residual, since two distinct primes >Y would have product >n. For fixed Y=n^delta with delta<1/2, however, the product bound does not contradict the upper bound n^|U| for the product of all residuals. Nor is a modulus of size greater than n by itself an impossibility: CRT merely restricts n to a residue modulo that modulus, and its smallest representative may be small. Thus counting distinct large primes or bounding shared prime factors is not sufficient to prove existence; a uniform constraint on private prime obstructions or a substantially stronger signed-tail estimate is needed.

## 3. Concrete finite witness to the private-prime gap

An exact trial-division search found n=10086935 (7 mod8). Fix b=4 and d=0,1,2, with a=c=0. The three shifts and residuals are:

| s | n-s | factorization |
|---:|---:|---|
| 6562 | 10080373 | 1487 * 6779 |
| 6586 | 10080349 | 1667 * 6047 |
| 7186 | 10079749 | 1091 * 9239 |

All six factors are distinct primes congruent to 3 mod4, greater than 625. Each residual is a product of two distinct inert primes, hence fails the two-square condition while surviving every inert-prime test up to 625. No shared-prime support is present. These shifts are a small admissible row, NOT an entire separated exponent box and NOT a counterexample to Sun's conjecture. The example is only an exact illustration that private-prime obstructions occur even in the genuine smooth-shift family. A Rust regression verifies all products, primality, residues and the two-square rejection.

## 4. Remaining work and formalization

The previous corrected Lean CI has passed all nine supporting declarations, with standard axioms only (propext, Quot.sound, Classical.choice); these are elementary reductions, not the analytic argument or the full upstream conjecture. Previous Rust parity sieve run passed 34/34 tests. This note's graph bound is an informal elementary proof. Next consider a distinct uniform route, in particular whether special near-square or nonlinear descent identities bypass the private-prime problem. If no credible route survives, consolidate and assess exhaustion rather than merely iterating increasingly restricted estimates. No full solution, novelty or external prize claim.
