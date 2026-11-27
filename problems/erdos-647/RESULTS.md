# Results

2026-11-27: campaign initialized. Source review and baseline implementation only.
CI tests and proof compilation pending. No new exclusion bound, no solution,
no prize claim. The previously reported search to 10^22 makes brute force an
inappropriate primary strategy. Next: inspect CI results, reproduce known
modular restrictions, then seek stronger ones.

## 2026-11-27 — baseline verified

[CI run 46070206641](https://github.com/sguzman/lemora/actions/runs/46070206641):
Rust job 140745052949 passed four tests. Limit=1000000, delta=0, candidates
above 24=0; hits=[2,3,4,5,6,8,10,12,24]. This is reproduction, not a new bound.
Lean job 140745053265 was still running when checked.

Pass 1: [modular audit](MODULAR_AUDIT.md). Independent enumeration reproduced
96 residue classes conditional on prior forcing lemmas. New Rust regression
written, not yet CI-verified. £25 is offered for a positive example; finite
exclusion does not qualify. No new solution.

Pass 2: [constructive audit](CONSTRUCTIVE_AUDIT.md). Parked after two passes; no new witness or eligible result. Lean setup/check/artifact steps passed on first job, final job and exact axiom logs pending.

## Final primary CI evidence — 2026-11-27

- Run 46070206641, Lean job 140745053265: completed success, Mathlib and core smoke passed.
- Formal Conjectures pin: 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
- Lean toolchain: leanprover/lean4:v4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6).
- lemora_smoke: no axioms; lemora_mathlib_smoke: [propext].
- Lemora.Erdos647.interval_obstruction and shift_equiv: [propext, Quot.sound] each.
- Pinned erdos_647 declaration matches dossier.
- Run 46070488526, Rust job 140745991069: five tests passed, including modular sieve; same scan to 10^6. Second Lean job still running when checked; primary Lean verification already passed.

These are verified auxiliary arithmetic theorems and reproduced computations, not a solution. Campaign remains parked.
