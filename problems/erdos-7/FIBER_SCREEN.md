# Pass 2 — prime-fiber capacity screen

2026-11-27. Objective: derive and test a residue-independent obstruction that
improves the ordinary density bound. Budget: one scan of odd multiples of 45
up to 10^6, with at most 11,111 periods; no search over residue assignments.

## Derivation

Let L be a positive integer, p a prime dividing L, and D a set of distinct
divisors m>1 of L. A class modulo m occupies L/m residues modulo L.
Partition the residues modulo L into p fibers by residue mod p. If p does
not divide m, the class occupies exactly L/(pm) points in each fiber (CRT).
Consequently each fiber contains at least
U = max(0,L/p - sum_{m in D,p not dividing m} L/(pm))
points missed by all non-p classes. Select any U of these points in each
fiber. A class with p dividing m lies in a single fiber and can cover at
most min(U,L/m) selected points. Thus coverage requires

    sum_{m in D,p dividing m} min(U,L/m) >= p U.

Strict failure is a certificate of noncoverage for any assignment of residues.
Using all nontrivial divisors of L is safe: any covering using a subset could
be extended by adding one arbitrary class for each unused divisor, retaining
coverage and distinctness. The screen can therefore exclude a whole period.

Example: L=945, p=3, all divisors m>1. Ordinary density numerator 975>945;
U=198 and total capped capacity 507<594. No such cover. This is a small
illustrative calculation, not a new frontier exclusion.

## Exploratory result

Independent JavaScript enumeration: among odd multiples of 45 through
1,000,000, 1,529 pass the ordinary density bound and 1,312 of those fail
the fiber screen; 217 remain unscreened by these two necessary conditions.
No survivor is a verified cover. The Rust regression reproduces this
calculation, pending CI. This is not a Lean theorem or new literature record.

## Literature boundary

[Dai et al., arXiv:2611.15110](https://arxiv.org/abs/2611.15110) reports that
45 divides the LCM and the minimum modulus is at most 9. Only the abstract
was accessible here, not the full proof. The sample assumes the 45 restriction
for benchmarking; the screen's derivation itself does not assume it.

[Öztürk's reported peel/grid/matching certificates](https://erdosproblems.ai/wiki/library/covering_systems/ozturk_2026_closed_form_nonexistence_odd_covering_systems)
already describe a much larger exclusion (below 11,486,475); independent
validation and novelty comparison pending. [Knox's work](https://github.com/BrettKnox/open-problems-lab)
also describes stronger overlap screens. Do not claim novelty for this
elementary capacity bound. Next: assess whether multi-fiber packing or
conditional overlap yields a genuinely useful stronger obstruction beyond
known methods; otherwise park under the queue policy. No prize earned.
