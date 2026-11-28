# Campaign review — Erdős 1052

2026-11-28 UTC. Target: finiteness of unitary perfect numbers (UPNs).
No solution, new example, confirmed novelty, lease or submission.

## Evidence
- Mathematical CI [46085740932](https://github.com/sguzman/lemora/actions/runs/46085740932), commit e5e4a4688f18c6d43bde2b1f2d1cf7f37d52d7cd: 18 Rust tests passed and 14 supporting Lean lemmas checked with standard axioms only or none. No sorryAx. Full dependency and reconstruction theorems are informal.
- [Manuscript](paper/unitary-perfect-reductions.tex), commit 9b16675dae9993e8df2c0055af9713c768e7b681. Build [46091488308](https://github.com/sguzman/lemora/actions/runs/46091488308) completed successfully (2026-11-28 UTC).
- Primary source checked directly: Subbarao and Warren, Canadian Mathematical Bulletin 9 (1966), 147–153, https://doi.org/10.4153/CMB-1966-018-4. Lemma 1 and remark (3.6), p.149, already establish the parity valuation budget; Theorems 3 and 4, pp.152–153, establish finiteness at fixed even exponent and fixed component count. Thus our budget DP is an implementation/refinement on fixed support, not a new valuation theorem. Graham's squarefree odd-part classification remains prior art; full proof audit outstanding.

## Results and limits
- Weighted cuts constrain all proper subsets; strong connectivity and source-SCC structure overlap prior work. Congruence-domain propagation avoids the invalid monotonicity of provisional exponents.
- Exact parity-cost abundance envelope excludes 241 of 265 otherwise viable configurations in a 11830-case diagnostic; no new search frontier.
- Given exceptional components, squarefree completion is unique if it exists, by exact successor factorization and strict prime descent. All five known UPNs reconstructed in tests. Basin compression gives strict ratio and external-supply constraints; novelty unconfirmed.
- The relaxed two-basin constraints admit arbitrarily large parameters: q0=2^a, q1=3^e, M0=3*2^(a-1), M1=4*3^(e-1), a>=1,e>=2. This satisfies both strict ratio intervals, total product and external valuation requirements, but is not asserted realizable. Hence those compressed constraints alone cannot bound even a or e.

## Global-bound assessment
A fixed count bound or fixed even-exponent bound would suffice by the 1966 results. Neither is currently obtained. Indeed, for any fixed number k of integer components q_i>=2 with product of (1+1/q_i)=2, sorting components gives a finite search tree: after a proper prefix with ratio R<2 and m remaining entries, the next component x satisfies (1+1/x)^m>=2/R, hence x<=1/((2/R)^(1/m)-1). This is a finite recursion, not a uniform bound on k. The parity bound k<=a+2 (count including 2) provides no absolute bound on either quantity. The fixed-support budget envelope ignores most compatibility constraints; allowing primes 1 mod 4 yields no uniform abundance bound via reciprocal sums. Squarefree descent solves completion only after the exceptional set is fixed, and compressed basin relaxation loses realizability. Repeating bounded-box enumeration cannot settle finiteness. A proof based on primitive divisors or smooth successor values would need a new uniform bound on the number/size of exceptional components, not just a finite list of seed classes.

## Disposition
Parked following successful manuscript build verification. Sustained campaign has no presently credible global-bound route; this is not a claim of exhaustion. Revisit if a realizability obstruction for exceptional basins (especially two exceptional components), a uniform bound on exceptional seeds/count, a verified new cyclotomic or smoothness theorem linking to all UPNs, or relevant new literature becomes available. Preserve all artifacts. No further blind bounded sweeps.

## Resumed campaign checkpoint — 2026-11-28 UTC

The subsequent basin campaign has formalized the exact global incoming-valuation identity and unique-parent rule. New declarations in `Reductions.lean` show that, under the 2/3-exception profile, each prime factor of an odd cofactor congruent to 1 modulo 3 is an exponent-one component base; this yields cofactor squarefreeness. They also prove that no such child can lie in the root support of `2^a+1`, since it would have two distinct parents. These steps compose into a conditional `basin.card+5≤a` profile theorem.

The result still assumes child closure within the basin and the exact basin valuation sum `a-1`. Therefore the actual two-exception basin is not yet shown to obey this bound, and the fixed-support or global finiteness gap remains. The campaign is active again under the owner's sustained-research instruction. Next: derive basin closure and the exact sum from the directed component graph and compressed product identity, or isolate a precise obstruction. Novelty remains unverified.
