# Shared-cover repair and structured dense inputs

2026-11-28 UTC. Bounded structural follow-up to SURROGATE_BARRIER.md. These are elementary sufficient bounds, not a solution of the unrestricted problem. Novelty unverified.

For any input set A of n distinct integers >=2, M=max A, and any positive length-M interval I, fix an integer k in [0,M]. Select the first k positions as a common block C. Write N_A(d)=#{a in A:d divides a}. Its valuation demand at prime p is D_p=sum_{j>=1}N_A(p^j). The block contains at least floor(k/p^j) multiples of p^j. Define the nonnegative discrepancy budget

E_A(k)=sum_{p^j<=M, j>=1} max(0,N_A(p^j)-floor(k/p^j)).

Only finitely many nonzero terms occur. The sum of positive prime valuation deficits after selecting C is <= E_A(k): extra contributions from powers >M cannot increase a deficit. For each deficient prime, independently select previously unused positions carrying positive valuation until the deficit is repaired. The whole interval is feasible by factorial dominance, so this can be done; each added position reduces the current integer deficit by at least 1, and helps or leaves unchanged every other demand. Thus at most E_A(k) further positions are required. We obtain the uniform bound tau<=min(M,k+E_A(k)). In the complement formulation the remaining positions may be deleted while respecting the surplus of each prime. This construction genuinely shares the initial k positions across all primes, unlike additive surrogate grouping. It remains a sufficient bound and is not claimed optimal.

## Primitive progressions

Suppose A is the disjoint union of at most t finite arithmetic progressions, each with positive step d and initial term a coprime to d. For any prime power q, the count of multiples of q in a progression of length l is zero when its prime divides d, and otherwise at most ceil(l/q) (invert d modulo q). Summing yields N_A(q)<=floor(n/q)+t; indeed sum ceil(l_i/q)<=sum(l_i/q+1)<=n/q+t. Consequently E_A(n)<=t Q(M), where Q(M) is the number of prime powers <=M. The prime number theorem gives pi(M)=O(M/log M); powers of exponent >=2 number at most sqrt(M) log_2 M. Hence Q(M)=o(M). For fixed t and M=O(n), tau<=n+o(n) uniformly in every shift and all such progressions. The bound also holds when t Q(M)=o(n). No need to invoke asymptotic prime counting for the finite bound.

This handles A_n={4,7,...,3n+1} from SURROGATE_BARRIER.md with t=1: the additive separate grouping bound eventually saturates at M, but a shared block and repairs give n+o(n). This is not an improvement to the unrestricted best bound. The proof does not generalize to arbitrary A: if many p-power counts exceed the block baseline substantially, E_A(k) may be large. The same repair argument applies to nonprimitive progressions with large common divisor only after the common-divisor reduction; a union of nonprimitive progressions needs additional overlap control and is not covered here.

## Implementation and verification

Rust block_repair builds a common block, then selects largest unused valuations for each deficient prime. discrepancy_bound gives the exact arithmetic sufficient budget, capped at M. Two regression tests include 2,945 primitive progression/shift controls, plus every nonempty subset of {2,...,8}, every block length and nine shifts. CI pending. Previous Rust 25/25 passed. Earlier manuscript compiled and scalar Lean checks passed; the full Bruhat theorem still not Lean verified.

## Reassessment

The direct integer triple extension is disproved; bounded additive grouping is asymptotically insufficient; shared-block repair succeeds on low-discrepancy structured inputs but does not control high concentration in many divisor classes. No credible route from these results to the universal 2n bound is established. Complete this bounded pass by verifying new tests and consolidating the research note, then park #708 unless a specific mechanism for simultaneous high-discrepancy repair, a new structural theorem, or a verified literature opening emerges. Continue to next ranked candidate after closure. No external submissions or award claim.
