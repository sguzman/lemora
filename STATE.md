# State — 2026-11-27

Goal: prize-focused original mathematical research, reproducible Lean verification and eventual contribution to Left to Solve.

Prize queue: research/PRIZE_ROADMAP.md and research/prize-queue.json. Ten ordered candidates; #647 and #7 parked, #128 active. Owner directed queue execution on 2026-11-27.

## Execution resumed — 2026-11-27

Owner paused research and clarified broad research autonomy, Lean formalization and LaTeX publication milestones. See research/RESEARCH_POLICY.md. #647 and #7 are parked after preliminary screening, not abandoned. #128 remains the current candidate. Owner explicitly resumed. Queue execution_paused=false; revised research-depth policy applies.

## Current checkpoint

- Bootstrap source: Nix shell, pinned OMA snapshot, derived Formal Conjectures pin,
  workspace wrapper, core and Mathlib smoke tests, research/submission guidance.
- Initial Nixpkgs SHA was rejected by GitHub HTTP 422. The intermediate 25.11 branch was superseded at the owner's request by nixos-26.05, reusing Aevral and IntegraX's exact locked revision 0dc498bfe49baeb18b0f9891e800b53bb2603193 and existing narHash. Local Nix shell subsequently succeeded using this lock; exact cache reuse is not measured.
- Lean/Lake currently managed through Nix-provided elan, using the upstream
  lean-toolchain file; full Nix-store packaging is not yet implemented.
- Erdős #647 and #7 parked, #128 active under authorized queue rotation; no lease acquired, no external submission.
- Verification: initial CI failed at lock generation (run 46062008570); local setup failed at the same step. Replacement lock and lightweight setup passed CI and local browsing; see recovery checkpoint below.
- Lockfile: copied verified source metadata from Aevral's existing lock; validated by local shell setup and CI.
- Local setup target: x86_64 Linux, Arch/EndeavourOS; NixOS and aarch64 unverified.

## Next steps (ordered)

1. #7 final CI 46070945239 completed successfully, 12 tests passed; parked dossier evidence updated.
2. Active #128: weighted verifier CI job 140749888947 passed; Lean pending. Prior census inspected; original statement checked. New sustained direction: weight-neighborhood certificate, see TRANSPORT.md; two new Rust tests and scalar Lean monotonicity lemma pending CI. Run 46071690109 Lean failed before checking lemmas due to cached Elan already installed; wrapper fixed, repeat-prepare regression added. Run 46071816675 pending. Integer-region algorithm implemented, see REGIONS.md; three new tests pending CI. Run 46071916727 Rust region verifier passed; Lean still pending. Continuous convex-hull certificate derived in CONVEX.md, Rust checks and scalar Lean lemma added. Exact segment copositivity test and Petersen example added in SEGMENTS.md, two Rust tests and scalar Lean lemma pending. Next: collect all CI evidence; assess higher-dimensional diagonal-budget certificates and compare stability/copositivity literature, then decide whether a substantive family theorem warrants a manuscript. Prize polarity and pinned target still need checking.
3. Pursue sustained research when credible, treating initial screening as a checkpoint rather than a hard cap. Reassess parked candidates; formalize and draft manuscripts at promising milestones. No external submissions or costs without approval.

No new mathematical solution or award. Remote research is independent of local setup.

## Low-bandwidth recovery — 2026-11-27

Local Nix shell succeeded; OMA full checkout failed with HTTP/2 reset and early EOF. The pinned OMA tree contains ~312 MB of file contents. Replaced checkout with hash-verified individual files (~3.63 MB total) and catalogue-only browse. Old partial checkout retained. Direct catalogue proofs only for lightweight checking; full submission checks and reductions require the official full repo. Formal Conjectures, Lean and Mathlib still need downloads; retries added, completed files reused where supported. Runtime: local browse succeeded (owner transcript 2026-11-27 15:06 local, catalogue reached 100% with no reported error). CI run 46066902951 passed lock generation, shell/syntax checks, prepare and core Lean smoke. Mathlib cache and Mathlib smoke were not included in that CI run. Resume after an interruption has not been tested.
