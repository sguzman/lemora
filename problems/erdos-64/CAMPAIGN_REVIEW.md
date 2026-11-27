# Erdős 64 — sustained campaign review

2026-11-27. Status: parked, unsolved. Exact general minimum-degree-three
target in RESEARCH.md. No prize solution, confirmed novelty, external
submission, or payment. Cubic-only results do not imply the general target.

## Retained evidence

- TWO_CUTS.md / THREE_CUTS.md: minimal-counterexample closure and exact
  terminal-spectrum composition constraints.
- GADGET_WINDOWS.md: reproduced H7 and H15 terminal intervals.
- MIXED_GADGETS.md: informal complete exclusion of arbitrary H7/H15
  mixtures on finite simple cubic bases, including bridges.
- INTERVAL_SCORE.md: generalized sufficient criterion on bridgeless bases;
  n7+17*n15 >= 3*(nBare+nTriangle), including equality. Draft
  paper/interval-score.tex compiled in CI 46080473591.
- MARKSTROM_DELETIONS.md / TWO_PORT_BLOCKS.md: all 96 vertex deletions
  and 1,041 edge deletions of fixed known near-counterexample graphs
  retain 16-cycles. No independent complete cubic census claimed.
- TWO_PORT_RINGS.md / RING_SUMSETS.md / RING_CRITICAL.md: conditional
  counterexample criteria, broad-spectrum cutoff, critical-ratio
  fringe classification; no admissible realizing block found.
- COMPONENT_QUOTIENT.md / QUOTIENT_PEEL.md: exact criticality criterion,
  component-count bound, polynomial-time peeling, local C4/C8 rules.
  No stronger general density bound proved.

Final CI https://github.com/sguzman/lemora/actions/runs/46081974192:
both verifier and Lean successful (26 Rust tests); previous run 46081512519 checked 15
supporting scalar lemmas. Manuscript compilation successful, not peer
review. All graph-level proofs remain informal; exact finite regressions
are not universal certificates. Literature overlap and originality are
unconfirmed, including unavailable excess-degree proof repository (404).

## Why park

The obstruction technique excludes construction families rather than
general graphs. The promising ring criterion is conditional on a block
that we could not construct; existing near-counterexample data did not
supply one. Quotient reductions do not yield a stronger global theorem.
Further naive enumeration duplicates the published frontier. Preserve all
code and proofs rather than prolonging this stalled approach.

## Revisit triggers

Find an internally dyadic-free admissible block satisfying the ratio,
modular or fringe criterion; a rigorously stronger structural bound;
a tractable new construction beyond the known census; or a verified
literature advance creating a credible proof path. Full graph-level
formalization and novelty audit remain required for publication.
