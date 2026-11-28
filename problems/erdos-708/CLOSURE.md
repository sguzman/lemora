# #708 campaign closure — 2026-11-28 UTC

Unrestricted Erdős #708 remains unresolved; no prize claimed. Retain original source/eligibility audit in RESEARCH.md. This is a research pause with explicit revisit conditions, not a claim of impossibility.

## Preserved results
- VALUATION_PATTERNS.md: exact minimal prime profiles and CRT worst-shift reduction.
- ADAPTIVE_ASSEMBLY.md: ordered capacities, common divisor reduction and conflict graph assignment.
- FIXED_TYPE_MATCHING.md: restricted 2n for <=4 fixed types.
- TWO_PRIME_HINGE.md: fractional two-prime result; prior art overlap noted.
- INTEGER_DOMINANCE.md and paper/integer-two-prime-dominance.tex: informal bivariate integer dominance using classical Bruhat rank criterion, exact 2n for <=4 primes with arbitrary exponents. Manuscript compiled (3 pages) run 46097477187. Full theorem not Lean formalized; independent review/novelty unverified.
- THREE_PRIME_BARRIER.md: actual interval requiring 6 positions for 5 inputs; disproves proposed three-prime dominance, not 2n.
- SURROGATE_PAIR_COSTS.md and SURROGATE_BARRIER.md: stronger pair bound and proof that any bounded-size additive grouping ultimately fails on primitive progression family.
- SHARED_BLOCK_REPAIR.md: common-block plus repair bound, n+o(n) for bounded unions of primitive progressions with M=O(n).

Final CI 46097871981 passed: 27 Rust tests and 7 supporting Lean lemmas, all with standard axioms only. CI verifies code/scalar lemmas, not full mathematical results. No independent external referee. No original claim submitted. 

## Revisit conditions
Resume if a credible simultaneous high-discrepancy repair theorem, a new way to bound union size rather than sum of group costs, a verified useful intermediate-density literature advance, or a specific new asymptotic construction emerges. Do not repeat direct three-prime dominance or bounded additive grouping (proved insufficient). Recent November 27 external claims not fully reviewed; priority may be reassessed when full text available.
