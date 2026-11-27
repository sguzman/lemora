# Erdős 470(i) — odd weird numbers

2026-11-27. Active mathematical screening. Exact target fetched
from FormalConjectures/ErdosProblems/470.lean at
9097e2f90e66d2f6244209cb1c07f7120d17ec53:

    theorem erdos_470.parts.i : ∃ n : ℕ, n.Weird ∧ Odd n := by
      sorry

A weird number is abundant and not pseudoperfect: for positive n,
the sum of its proper positive divisors exceeds n but no subset
of those divisors sums to n. For a negative answer, formalize the
negation of this existential target. Part ii (infinitely many
primitive weird numbers) is a separate question.

## Frontier and reward audit

- Wenjie Fang, Searching on the boundary of abundance for odd weird
  numbers, arXiv:2207.12906, https://arxiv.org/abs/2207.12906:
  reported exhaustive exclusion below 10^21. Abstract inspected;
  full algorithm and certificate not independently reproduced.
- OEIS A006037 https://oeis.org/A006037 reports additional exclusion
  below 10^28 for abundance below 10^14; conditional domain, not
  a general bound.
- Liddy and Riedl (2018), https://ideaexchange.uakron.edu/honors_research_projects/728/:
  at least six distinct prime divisors necessary according to pinned
  Formal Conjectures and maintained problem index; proof to audit.
- Maintained index search result https://www.erdosproblems.com/prizes/10/open
  reports Guy's B2 attributes $10 to Erdős for resolving existence
  of odd weird numbers. Direct page returned 403; original book and
  actual award availability not verified. Index says no prize mentioned
  in Er87b for second question; do not count part ii as an advertised
  award. No claim, lease, submission, or costs.

## Screening plan

1. Build exact factorized divisor/abundance verifier using checked u128
   arithmetic, complement subset-sum (target sigma(n)-2n), and explicit
   Inconclusive for overflow or budget exhaustion. Known even weird
   controls, odd abundant pseudoperfect controls, exhaustive small
   comparison only as validation. No new brute force below 10^21.
2. Read Fang's actual search method and derive or audit factor-tree
   pruning, especially primitive abundant boundary and divisor subset
   sum certificates. Compare prior art before claiming stronger bounds.
3. Seek a constructive family from near-abundant odd cores and prime
   multipliers or a provable exclusion in an uncovered family. State
   exact budget and falsifiable objective before experiments. Do not
   extend blind search or treat synthetic abundance as a witness.

No solution established. Next: verifier and full literature audit.

Full Fang method audit and related core-gap literature: PRIME_EXTENSIONS.md. Amato et al. arXiv:1803.00324 section 1 reports historical $10 example/$25 nonexistence proof; actual payment unverified.
