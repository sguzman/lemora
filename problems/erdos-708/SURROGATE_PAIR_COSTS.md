# Surrogate pair costs

2026-11-28 UTC. The proved integer dominance lemma permits a stronger bound than counting original input incidences. For each prime p let c_p be the minimum cardinality of a subset of [1,M] whose p-valuation reaches the input demand. For each pair p,q let c_pq be the analogous simultaneous minimum. The original input subsets show feasibility. Integer two-prime dominance transports each optimal subset to every positive length-M interval without increasing its cardinality. Single-prime dominance follows from nested divisor counts. Union over disjoint prime groups is safe, even when their selected positions overlap.

Consequently a matching F gives tau <= sum_p c_p - sum_{pq in F}(c_p+c_q-c_pq). Each edge saving is nonnegative (union of singleton covers), and maximum-weight matching minimizes this partition bound. Cap at M. This is at least as strong as the previous incidence-count bound because for each grouping the surrogate minima are <= the counts of inputs intersecting the groups. It does not assert joint optimality of the actual selected union across groups.

## Previous five-type pairing barrier overcome

A consists of all ten triples of distinct primes from {2,3,5,7,11}, M=385. Each demand is 6. Exact independent JS DP gives singleton costs (1,2,2,3,3), sum 11. Pair cost table (upper triangle): 2-3:2, 2-5:3, 2-7:3, 2-11:4, 3-5:3, 3-7:4, 3-11:4, 5-7:4, 5-11:5, 7-11:6. Maximum matching saves 2 (e.g. 2-3 and 5-7), so tau<=9 for every shift, vs previous bound 24 and conjectured 20. This is a certificate, not exact worst-case tau.

Explicit surrogate subsets: for 2,3 take {288,162} (sums 6,6); for 5,7 take {125,245,175,343} (sums 6,6); for 11 take {121,242,363} (sum 6). These sets give 2+4+3=9; the pairwise dominance theorem transports each separately to the target interval.

Rust implementation computes singleton costs by descending valuations and pair costs by saturated-state DP, then uses the existing bounded bitmask maximum matching technique. Shared budget charges generated columns and attempted DP transitions. New regression tests scheduled. More promising direction: bound surrogate costs in terms of M and demand profiles without computing every pair, and investigate whether the sum of such optimized group costs has a universal <=2n bound or explicit barrier. Do not assume this suffices for growing prime support. No novelty claim.

Prior manuscript compilation verified: run 46097477187, integer-two-prime-dominance.pdf 3 pages. Prior Bruhat replay Rust 21/21 passed. Full theorem-level Lean proof and independent review pending.

Follow-up: [SURROGATE_BARRIER.md](SURROGATE_BARRIER.md) proves the optimized additive bound saturates at M on a primitive intermediate-density family for sufficiently large n. The pair bound is valid but cannot alone prove the unrestricted conjecture.
