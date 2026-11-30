# Shallit #4 research reassessment — 2026-11-28 UTC

Historical £50 offer; no confirmed eligibility or award. The full separation ratio problem remains open; Nicol's indexed lower bound is unchanged. No external submission/contact.

## Results retained
- RESEARCH.md: directional NFA conventions, exact-length formulation, known lower and elementary combined upper bound.
- search/: dependency-free exact bounded transition-table search, independent acceptance-set oracle, fiber and rank compression diagnostics.
- POLYNOMIAL_REPLACEMENT.md: auxiliary replacement length O(N log² N) instead of enumeration-based N^{O(N)}, informal counting/averaging proof.
- COMMON_RANK_SUFFIX.md: standard cubic single-table minimum-rank compression, restricted polynomial replacement alphabet, lcm in place of factorial.
- UNIVERSAL_SUFFIX_BARRIER.md: binary substring detectors force exponential length for a universal rank word over the full alphabet. Does not rule out a single-exponential construction or restricted generator alphabet.
- paper/replacement-and-rank.tex: consolidated manuscript; Replacement.lean: scalar arithmetic lemmas only.

Final CI 46098671315 passed (11 Rust tests and three supporting Lean lemmas, standard axioms only); manuscript CI 46098671280 passed (2 pages). Full theorem-level formalization, independent review, complete source audit and novelty assessment remain outstanding. No improved asymptotic separation ratio is claimed.

## Revisit conditions
A concrete exp(O(N)) common suffix for the special legal-block generators, a proof replacing minimum-rank saturation by a weaker property sufficient for the power construction, or a genuinely different short hard-pair construction. Avoid further isolated single-table rank savings unless they yield a simultaneous bound. The overall enumeration cost remains exp(O(N log N)). Park after final available CI is verified, not because the problem has been disproved.
