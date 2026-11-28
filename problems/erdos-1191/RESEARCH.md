# Erdős #1191(i) — infinite Sidon set density obstruction

2026-11-28 UTC. Campaign 2 rank 5; $1000 historical shared offer to clear up associated questions, not established as a separately payable reward for part (i). Pinned exact [Lean target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1191.lean) inspected. Category research open. For every infinite Sidon set A of naturals, write A(x)=|A intersect [1,x]|. Part (i) asks whether liminf A(x) sqrt(log x/x)=0, x through naturals. A positive liminf construction disproves it and also answers part (ii). Part (ii) asks for some positive logarithmic exponent c with liminf A(x) (log x)^c/sqrt(x)>0; remains reserve. The pinned known variant gives a finite universal upper constant rather than zero. Exact Sidon conventions and historical proof still to audit.

## Source screen
- https://www.erdosproblems.com/prizes/1000/open (indexed excerpt corroborates known constant bound; direct current individual status/payout not independently confirmed).
- https://erdosproblemaday.com/report/1191 (secondary working report references historical shared offer, classical bounds and computational diagnostics; not an independent proof audit).
- https://doi.org/10.1007/s00605-026-02211-4 and https://arxiv.org/abs/2607.20753 (2026 zero-sum Sidon-type paper; indexed text reports Ruzsa explicit exponent sqrt(2)-1, not a solution of the logarithmic problem). Read full relevant statements before using.
- https://people.math.ethz.ch/~kowalski/additive-combinatorics.pdf (indexed classical liminf constant bound; proof not yet audited).
- https://www.erdosproblems.com/1191 (primary problem source; status not independently confirmed live).

## Next concrete work
Reconstruct classical short-difference packing and scale-energy bound. For any collection of disjoint integer intervals partitioned into cells of width H, the within-cell positive differences of a Sidon set are all distinct and <H. Thus sum over cells binom(n_cell,2) <= H-1. Apply Cauchy-Schwarz per interval to lower-bound this by (n_interval^2 / number_of_cells - n_interval)/2; select scales where the linear error is controlled. Audit classical literature to distinguish reproduction from refinement. Investigate equality/stability, multi-scale shared difference budget and cross-scale differences. Build exact Rust controls only when they test a proposed inequality; formalize promising intermediate lemmas. No claim of novelty or solution. No lease or submission.

## Residue energy

[RESIDUE_ENERGY.md](RESIDUE_ENERGY.md): O'Bryant's 2026 constant identified; independent sliding-window proof, finite residue penalty and extremal weighted L² stability. New Rust and scalar Lean checks pending. No novelty or unconditional improvement.

## Conditional endpoint localization

[LOCALIZATION.md](LOCALIZATION.md): joint short-difference and position-exponent law at saturation, almost all differences realized, compatible marginal model. Two exact finite controls pending. No unconditional improvement or novelty claim.

## Shared-endpoint triangles

[TRIANGLES.md](TRIANGLES.md): saturation forces polynomially many actual comparable-gap triangles; independent endpoint model reproduces marginals but fails triangle consistency almost surely along dyadic scales. Does not exclude correlations. New finite regression pending.

## Clique assessment and consolidation

[CLIQUES.md](CLIQUES.md): conditional upper and lower local clique estimates are compatible; no correlated endpoint obstruction. [Manuscript](paper/stability-and-localization.tex) consolidates all results. New clique regression and manuscript CI pending.

## Closure

Final CI 46101633863 passed (7 Rust tests, 3 supporting scalar Lean lemmas with standard axioms only); manuscript CI 46101633860 passed (3 pages); Bootstrap 46101633894 passed. Parked with [revisit triggers](CLOSURE.md). No unconditional improvement or novelty claim.
