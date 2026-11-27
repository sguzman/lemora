# Erdős 470(i) — campaign review

2026-11-27. Parked, unsolved. Exact existential Lean target in
RESEARCH.md. No odd weird example, nonexistence proof, original
publication claim, external submission or award.

Retained work:
- VERIFIER.md: bounded exact factored verifier and independent small
  comparisons, explicit budget/overflow outcomes.
- PRIME_EXTENSIONS.md, TWO_PRIME_EXTENSIONS.md, LAST_PRIME_POWER.md:
  reusable core-sum decomposition, inverse gap and two-prime
  factorization, final prime-power inversion and modular constraints.
- FINITE_BASES.md: finite branching proof for fixed distinct-prime
  count in the excess-630 route, including arbitrary exponents.
- BASE_SEARCH.md: bounded BigInt reference and checked Rust search;
  no new completed exclusion for k>=5. No replay of Fang's frontier.
- CORE_INTERVALS.md: conditional small-excess exclusion except 2 and
  interval propagation. EXCESS_TWO_AUDIT.md records established
  near-perfect literature and lack of a new global route.
- paper/odd-core-extensions.tex: consolidated technical note.
  Manuscript CI 46083873915 passed. Final mathematical CI
  46083669788 passed 15 Rust tests and 10 supporting scalar Lean
  lemmas. Full mathematical proofs remain informal.

Park because the fixed-excess search exceeded its budgets at five,
six and seven bases, and the alternative interval method leads to
the established difficult odd excess-two equation. No new frontier
or viable construction demonstrated. Revisit on a new compatible
gap, tractable beyond-frontier fixed-excess strategy, or verified
theorem on odd near-perfect numbers. Novelty remains unconfirmed.

Verification:
https://github.com/sguzman/lemora/actions/runs/46083669788
https://github.com/sguzman/lemora/actions/runs/46083873915
