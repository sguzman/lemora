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
