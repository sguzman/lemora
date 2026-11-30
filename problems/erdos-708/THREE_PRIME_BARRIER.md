# Three-prime integer dominance fails

2026-11-28 UTC. This is a limitation of the proved two-prime lemma, not a counterexample to Erdős #708. No novelty claim.

## Abstract obstruction

Take X={000,011,101,110}, Y={111,100,010,001}. Both have the same marginals; for every upper-orthant threshold the count in X is at most the count in Y (equal on one and two coordinates, strictly smaller on the triple intersection). The three doubletons in X sum to (2,2,2). Any three points of Y have some coordinate sum <2; all four are needed. Thus the abstract bivariate rank lemma cannot extend to three coordinates on the same hypotheses.

## Actual interval obstruction

A={6,9,10,12,15}, n=5, M=15, product=2^4 3^5 5^2. I={2305,...,2319}. Valuations at 2,3,5, indexed by offset j=1..15:

| j | v2 | v3 | v5 |
|---:|---:|---:|---:|
| 1 | 0 | 0 | 1 |
| 2 | 1 | 0 | 0 |
| 3 | 0 | 1 | 0 |
| 4 | 2 | 0 | 0 |
| 5 | 0 | 0 | 0 |
| 6 | 1 | 1 | 1 |
| 7 | 0 | 0 | 0 |
| 8 | 3 | 0 | 0 |
| 9 | 0 | 2 | 0 |
| 10 | 1 | 0 | 0 |
| 11 | 0 | 0 | 1 |
| 12 | 2 | 1 | 0 |
| 13 | 0 | 0 | 0 |
| 14 | 1 | 0 | 0 |
| 15 | 0 | 1 | 0 |

Any cover with <=5 positions would need at least four 3-divisible positions, since the 3-valuations of the five multiples are 1,1,2,1,1. To cover the 5-demand, two of positions {1,6,11} are needed. Thus exactly four 3-divisible positions including 6, plus one of 1,11 must be selected (there is no room for two positions outside the 3-multiples). Among the 3-divisible positions, only 6 and 12 have positive 2-valuation, totaling at most 3; the remaining chosen position 1 or 11 contributes zero. This contradicts the required 2-valuation 4. Six positions {1,2,3,6,9,12} suffice, so tau(A,I)=6. In particular the three-prime analogue of integer dominance fails for actual interval valuations even with M=max A, not just abstract arrays. It does not violate tau<=2n=10.

Discovery: independent JS 0/1 frontier DP in lexicographic loops M=5..24 (stopped at first observed failure at M=15), prime triples from {2,3,5,7,11,13}, combined minimal patterns. 52,762 profiles visited and 23,056,093 cells compared (includes failing cell); not a claim of global minimality across all prime triples. Reconstructed actual interval by direct search and checked all 2^15 subsets, obtaining exact cover 6. Two Rust regressions preserve both obstructions; CI pending. Previous bivariate proof unaffected.

## Research consequence

No unconditional three-prime grouping of cost r is available. Do not extrapolate the Bruhat argument by induction on dimension. Next seek a weaker triple-group cost (e.g. r plus a controlled defect, or 2r) that interacts with overlapping pair groups; alternatively exploit prime support size versus input distribution and shared interval positions in the established exact pair construction. Avoid repeated generic higher-dimensional dominance searches without new hypotheses.
