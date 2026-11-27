# State — 2026-11-27

Goal: prize-focused original mathematical research, reproducible Lean verification and eventual contribution to Left to Solve.

Prize queue: research/PRIZE_ROADMAP.md and research/prize-queue.json. Ten ordered candidates; #647, #7 and #128 parked; #64 active. Owner directed queue execution on 2026-11-27.

## Execution resumed — 2026-11-27

Owner paused research and clarified broad research autonomy, Lean formalization and LaTeX publication milestones. See research/RESEARCH_POLICY.md. #647 and #7 are parked after preliminary screening, not abandoned. #128 has since been parked; #64 is active. Owner explicitly resumed. Queue execution_paused=false; revised research-depth policy applies.

## Current checkpoint

- Bootstrap source: Nix shell, pinned OMA snapshot, derived Formal Conjectures pin,
  workspace wrapper, core and Mathlib smoke tests, research/submission guidance.
- Initial Nixpkgs SHA was rejected by GitHub HTTP 422. The intermediate 25.11 branch was superseded at the owner's request by nixos-26.05, reusing Aevral and IntegraX's exact locked revision 0dc498bfe49baeb18b0f9891e800b53bb2603193 and existing narHash. Local Nix shell subsequently succeeded using this lock; exact cache reuse is not measured.
- Lean/Lake currently managed through Nix-provided elan, using the upstream
  lean-toolchain file; full Nix-store packaging is not yet implemented.
- Erdős #647, #7 and #128 parked under authorized queue rotation; #64 active for mathematical screening; no lease acquired, no external submission.
- Verification: initial CI failed at lock generation (run 46062008570); local setup failed at the same step. Replacement lock and lightweight setup passed CI and local browsing; see recovery checkpoint below.
- Lockfile: copied verified source metadata from Aevral's existing lock; validated by local shell setup and CI.
- Local setup target: x86_64 Linux, Arch/EndeavourOS; NixOS and aarch64 unverified.

## Next steps (ordered)

1. #7 final CI 46070945239 completed successfully, 12 tests passed; parked dossier evidence updated.
2. #128 parked after sustained research; see CAMPAIGN_REVIEW.md. Near-uniform Clebsch proof for 4b<=11a derived, Lean scalar lemmas and Rust checks queued. Petersen known, matching-side universality refuted, arbitrary Clebsch proof unresolved; revisit trigger in prize-queue.json. Collect outstanding CI evidence (46076561455 and new run) without extending this campaign merely for tests.
3. Active #64: primary preprint frontier audited; reported exclusions n<=40 general, <=48 cubic, <=66 bipartite. Exact FC declaration pinned, $1000 advertised metadata verified; original offer/polarity unverified, no claim authorized. RESEARCH.md records scope and plan. Bounded Rust cycle verifier and Lean arithmetic lemmas committed, CI pending. Next: verify CI, audit minimality and doubling reductions against current literature before seeking stronger structural theorem.
4. Pursue sustained research when credible, treating initial screening as a checkpoint rather than a hard cap. Reassess parked candidates; formalize and draft manuscripts at promising milestones. No external submissions or costs without approval.

No new mathematical solution or award. Remote research is independent of local setup.

## Low-bandwidth recovery — 2026-11-27

Local Nix shell succeeded; OMA full checkout failed with HTTP/2 reset and early EOF. The pinned OMA tree contains ~312 MB of file contents. Replaced checkout with hash-verified individual files (~3.63 MB total) and catalogue-only browse. Old partial checkout retained. Direct catalogue proofs only for lightweight checking; full submission checks and reductions require the official full repo. Formal Conjectures, Lean and Mathlib still need downloads; retries added, completed files reused where supported. Runtime: local browse succeeded (owner transcript 2026-11-27 15:06 local, catalogue reached 100% with no reported error). CI run 46066902951 passed lock generation, shell/syntax checks, prepare and core Lean smoke. Mathlib cache and Mathlib smoke were not included in that CI run. Resume after an interruption has not been tested.
