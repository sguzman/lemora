# Prize research roadmap

Snapshot: 2026-11-27. This is an ordered research queue, not a prediction of success or earnings. All primary candidates were listed open on Left to Solve when checked. Difficulty is the site's heuristic (out of 100), not a success probability. Rewards are advertised historical offers, not guaranteed cash. Source links are per row in `prize-queue.json`.

## Ordered queue

| Rank | Problem | Advertised prize | Site difficulty | State |
|---:|---|---:|---:|---|
| 1 | [#647 — Divisor counts](https://lefttosolve.com/p/Erdos647.erdos_647) | £25 | 60/100 | parked |
| 2 | [#7 — Odd covering systems](https://lefttosolve.com/p/Erdos7.erdos_7) | $25 | 61/100 | parked |
| 3 | [#128 — Triangle-free graphs and sparse half-sets](https://lefttosolve.com/p/Erdos128.erdos_128) | $250 | 65/100 | parked; reassessment complete |
| 4 | [#64 — Power-of-two cycle lengths](https://lefttosolve.com/p/Erdos64.erdos_64) | $1000 | 68/100 | parked |
| 5 | [#470 — Odd weird numbers](https://lefttosolve.com/p/Erdos470.erdos_470.parts.i) | $10 | 65/100 | parked |
| 6 | [#1052 — Unitary perfect numbers](https://lefttosolve.com/p/Erdos1052.erdos_1052) | $10 | 65/100 | parked |
| 7 | [#470 — Infinitely many primitive weird numbers](https://lefttosolve.com/p/Erdos470.erdos_470.parts.ii) | Unverified | 65/100 | queued; eligibility deferred |
| 8 | [#32 — Sparse additive complements to primes](https://lefttosolve.com/p/Erdos32.erdos_32) | $50 (claimed resolution, audit pending) | 69/100 | queued; eligibility deferred |
| 9 | [#159 — Ramsey numbers R(C4,Kn)](https://lefttosolve.com/p/Erdos159.erdos_159) | $100 | 71/100 | parked |
| 10 | [#86 — C4-free hypercube subgraphs](https://lefttosolve.com/p/Erdos86.erdos_86) | $100 | 72/100 | parked |

#470(i) has a reported $10 offer; part ii has no verified documented offer. #647, #7, #128, #64, #470(i) and #1052 are parked; #32 is deferred pending independent review; #128 and #64 are prioritized for finite-witness potential and higher advertised rewards. #634 is on hold: accepted proof pending review. Avoid known-result formalizations and already settled targets as prize campaigns. No million-dollar targets in the initial queue; reconsider only on credible new evidence and owner approval.

## Candidate research plans

### 1. #647 — Divisor counts

- Methods: Modular obstructions, divisor lower bounds, certified intervals.
- Guardrail: A reported search through 10^22 makes naive enumeration inappropriate; verify literature and offer polarity.
- [Original problem](https://www.erdosproblems.com/647) · [Live Lean target](https://lefttosolve.com/p/Erdos647.erdos_647)

### 2. #7 — Odd covering systems

- Methods: Exact-cover/SAT constructions, CRT and prime-factor constraints.
- Guardrail: A finite covering would suffice; reproduce known restrictions before searching.
- [Original problem](https://www.erdosproblems.com/7) · [Live Lean target](https://lefttosolve.com/p/Erdos7.erdos_7)

### 3. #128 — Triangle-free graphs and sparse half-sets

- Methods: Graph blow-ups, optimization of sparse half-sets, SAT/ILP, structural bounds.
- Guardrail: A finite counterexample could suffice; audit rounding and exact constants in the original versus Lean statement.
- [Original problem](https://www.erdosproblems.com/128) · [Live Lean target](https://lefttosolve.com/p/Erdos128.erdos_128)

### 4. #64 — Power-of-two cycle lengths

- Methods: Cubic graphs, cycle enumeration, symmetry breaking, structural reductions.
- Guardrail: A finite counterexample could suffice; known bounds must be audited; finite tests cannot prove universality.
- [Original problem](https://www.erdosproblems.com/64) · [Live Lean target](https://lefttosolve.com/p/Erdos64.erdos_64)

### 5. #470 — Odd weird numbers

- Methods: Prime-power factorizations, abundance bounds, subset-sum certificates.
- Guardrail: Audit published exclusion bounds; no blind brute force.
- [Original problem](https://www.erdosproblems.com/470) · [Live Lean target](https://lefttosolve.com/p/Erdos470.erdos_470.parts.i)

### 6. #1052 — Unitary perfect numbers

- Methods: Multiplicative divisor sums, prime-power constraints, valuation bounds.
- Guardrail: Finiteness question: enumeration alone cannot settle it.
- [Original problem](https://www.erdosproblems.com/1052) · [Live Lean target](https://lefttosolve.com/p/Erdos1052.erdos_1052)

### 7. #470 — Infinitely many primitive weird numbers

- Methods: Parametric constructions, factor constraints, subset-sum obstructions.
- Guardrail: No separately documented offer verified; reassess eligibility before activation.
- [Original problem](https://www.erdosproblems.com/470) · [Live Lean target](https://lefttosolve.com/p/Erdos470.erdos_470.parts.ii)

### 8. #32 — Sparse additive complements to primes

- Methods: Covering constructions, sieves, asymptotic estimates.
- Guardrail: Finite experiments cannot prove the asymptotic target.
- [Original problem](https://www.erdosproblems.com/32) · [Live Lean target](https://lefttosolve.com/p/Erdos32.erdos_32)

### 9. #159 — Ramsey numbers R(C4,Kn)

- Methods: Extremal graph constructions and independence bounds.
- Guardrail: Asymptotic result; require a rigorous exponent improvement.
- [Original problem](https://www.erdosproblems.com/159) · [Live Lean target](https://lefttosolve.com/p/Erdos159.erdos_159)

### 10. #86 — C4-free hypercube subgraphs

- Methods: Symmetry-reduced cube search, product constructions, extremal inequalities.
- Guardrail: Finite density records are not an asymptotic resolution.
- [Original problem](https://www.erdosproblems.com/86) · [Live Lean target](https://lefttosolve.com/p/Erdos86.erdos_86)

## Execution protocol

1. Read STATE.md and prize-queue.json; resume the one active campaign. Check live status, recent literature and original prize terms before activating any queued problem. Compare the pinned statement to the original and record eligible proof/disproof directions; do not count special cases or weaker results as a solution.
2. Create a per-problem dossier with exact target, known frontier, approaches, experiments, verification and next step. Start with a literature pass, then approximately three distinct screening passes (not a hard limit) (e.g. structural reduction, constructive search, alternative mathematical method). Each pass must state a falsifiable objective and explicit computational budget before running.
3. Prefer mathematical pruning and independently testable certificates over extending brute-force bounds. Use Rust and Lean with Nix and bounded GitHub Actions jobs; no paid compute, no unnecessary repeated builds, and no local downloads needed to do remote research. Check CI results before making claims; preserve artifacts or compact evidence and logs in the repository.
4. At the screening checkpoint, plan sustained research if credible avenues remain; otherwise park with a reason, negative results and revisit trigger, and activate the next eligible candidate. Reassess parked candidates after initial screening. No arbitrary claim of exhaustion or endless repeated work. A parked problem may return if a new lemma, method or literature update changes its prospects. No automatic repeated polling loops.
5. A complete candidate must pass independent mathematical scrutiny, exact Lean target checking, axiom audit and original problem equivalence review. Distinguish finite exclusion, partial progress and complete resolution. Mark candidate-solved only after these checks; never claim the cash has been earned.
6. Stop for human approval before submitting externally, claiming a prize, contacting a third party, or incurring costs. The Foundation's discretion applies even after publication. Document authorship, AI use and relevant journal policies. No promise of payout or publication.
7. When initial screening finishes, review parked dossiers and prioritize credible sustained campaigns. When no credible research or verification remains, stop and report the queue state; do not silently invent more projects.

## Award eligibility

Left to Solve does not administer these prizes. The [Combinatorics Foundation](https://www.combinatoricsfoundation.org/erd%C5%91s-problems) says it may honor Erdős offers at its discretion; a novel solution must appear in a reputable peer-reviewed mathematics journal, with no earlier published solution. Check original offer wording, documentation, relevant direction and amount. A Lean proof, CI result, site points or partial progress does not establish payment eligibility. No payout is guaranteed. Use [live prize index](https://lefttosolve.com/prizes) for discovery and original sources for eligibility; verify current conditions before a claim.

Machine-readable state: [prize-queue.json](prize-queue.json). Active research state: [STATE.md](../STATE.md).


2026-11-27 update: #647 parked (see constructive audit). #7 award direction: $25 Erdős nonexistence; historical $300 Selfridge explicit example, current availability unverified.

2026-11-27: #7 parked after three passes; #128 activated.

## Research depth and publication milestones

See [RESEARCH_POLICY.md](RESEARCH_POLICY.md) for the owner's clarification on broad autonomy, sustained research, Lean and LaTeX milestone outputs, and the meaning of parking. This policy supersedes any earlier hard pass cap.

2026-11-27: #128 parked after sustained campaign. Petersen results are known consequences; arbitrary Clebsch weights remain unresolved. See [campaign review](../problems/erdos-128/CAMPAIGN_REVIEW.md). #64 is next pending activation audit.

2026-11-27: #64 activated for mathematical screening; original prize offer and polarity remain unverified. See [literature dossier](../problems/erdos-64/RESEARCH.md).

2026-11-27: #64 parked after sustained research; final CI succeeded. #470(i) activated after exact target and frontier audit. See [#64 review](../problems/erdos-64/CAMPAIGN_REVIEW.md) and [#470(i) dossier](../problems/erdos-470/RESEARCH.md).

2026-11-27: #470(i) parked after final Rust/Lean and manuscript verification. #1052 activated. See [#470 review](../problems/erdos-470/CAMPAIGN_REVIEW.md) and [#1052 dossier](../problems/erdos-1052/RESEARCH.md).

2026-11-28 UTC: #1052 parked after successful mathematical and manuscript CI. #470(ii) deferred for prize priority, retained in queue. #32 audit activated: the reported $50 applies to the O(log N) variant, for which October 2026 arXiv:2610.14127 claims a negative resolution; weaker little-o(log^2 N) target remains distinct. See [frontier audit](../problems/erdos-32/RESEARCH.md). No verified payout or independent confirmation of new preprint.

2026-11-28 UTC: #32 v3 audit completed at screening level, no independent full proof certification. Deferred for prize priority rather than marked solved. #159 next pending activation audit. See [#32 dossier](../problems/erdos-32/RESEARCH.md).

2026-11-28 UTC: #159 activated after original prize polarity and literature audit. $100 historical offer confirmed from extracted original text; no guarantee of payment. See [#159 dossier](../problems/erdos-159/RESEARCH.md). Next audit classical upper-bound proof and verify structural reductions.

2026-11-28 UTC: #159 parked after successful mathematical CI 46092623376 and final manuscript CI 46092893378. #86 activated for mathematical screening; exact pinned target inspected, reported $100 original wording unverified. See [#159 review](../problems/erdos-159/CAMPAIGN_REVIEW.md) and [#86 dossier](../problems/erdos-86/RESEARCH.md).

2026-11-28 UTC: #86 parked after final mathematical CI 46093697628 and manuscript CI 46093697621 passed. See [campaign review](../problems/erdos-86/CAMPAIGN_REVIEW.md). Initial queue screened: eight parked, two eligibility-deferred, zero active. Next reassess recorded revisit triggers before selecting any further campaign; stop if none is credible.

2026-11-28 UTC: [Queue reassessment](QUEUE_REASSESSMENT.md) complete. #128 reactivated for bounded audit of newly identified Nov 26 exact order-seven certificate claiming 0.0261 bound, not full solution. See [frontier dossier](../problems/erdos-128/FRONTIER_REASSESSMENT.md). Other dispositions unchanged.

2026-11-28 UTC: #128 bounded reassessment closed after exact certificate and classification tests and manuscript build. Initial queue complete, no active campaign. See [milestone index](MILESTONE_INDEX.md). No full prize solution. Preserve revisit triggers; no further automatic research within approved scope.
