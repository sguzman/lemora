# State — 2026-11-27

Goal: prize-focused original mathematical research, reproducible Lean verification and eventual contribution to Left to Solve.

Prize queue: research/PRIZE_ROADMAP.md and research/prize-queue.json. Ten ordered candidates; #647 parked after two passes, #7 active. Owner directed queue execution on 2026-11-27.

## Current checkpoint

- Bootstrap source: Nix shell, pinned OMA snapshot, derived Formal Conjectures pin,
  workspace wrapper, core and Mathlib smoke tests, research/submission guidance.
- Initial Nixpkgs SHA was rejected by GitHub HTTP 422. The intermediate 25.11 branch was superseded at the owner's request by nixos-26.05, reusing Aevral and IntegraX's exact locked revision 0dc498bfe49baeb18b0f9891e800b53bb2603193 and existing narHash. Local Nix shell subsequently succeeded using this lock; exact cache reuse is not measured.
- Lean/Lake currently managed through Nix-provided elan, using the upstream
  lean-toolchain file; full Nix-store packaging is not yet implemented.
- Erdős #647 parked, #7 active under authorized queue rotation; no lease acquired, no external submission.
- Verification: initial CI failed at lock generation (run 46062008570); local setup failed at the same step. Replacement lock and lightweight setup passed CI and local browsing; see recovery checkpoint below.
- Lockfile: copied verified source metadata from Aevral's existing lock; validated by local shell setup and CI.
- Local setup target: x86_64 Linux, Arch/EndeavourOS; NixOS and aarch64 unverified.

## Next steps (ordered)

1. #647 primary CI complete: Lean 4.33.1, FC 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib smoke and two lemmas passed; five Rust tests passed in second run. See RESULTS.md. Second Lean run was still running; no need to duplicate verification.
2. Active #7 pass 1 verified: six tests passed on CI 46070700814. Pass 2: prime-fiber capacity screen derived and exploratory benchmark recorded in FIBER_SCREEN.md; three Rust tests pending CI. Literature abstract checked, full proof unavailable.
3. Pass 3: audit existing peel/grid certificates and assess a stronger conditional overlap or packing obstruction. If no credible advance beyond published work, park #7 and activate #128. Record award polarity.
4. Update queue, dossiers, CI evidence and state. No external submission,
   award contact or spending without explicit approval.

No new mathematical solution or award. Remote research is independent of local setup.

## Low-bandwidth recovery — 2026-11-27

Local Nix shell succeeded; OMA full checkout failed with HTTP/2 reset and early EOF. The pinned OMA tree contains ~312 MB of file contents. Replaced checkout with hash-verified individual files (~3.63 MB total) and catalogue-only browse. Old partial checkout retained. Direct catalogue proofs only for lightweight checking; full submission checks and reductions require the official full repo. Formal Conjectures, Lean and Mathlib still need downloads; retries added, completed files reused where supported. Runtime: local browse succeeded (owner transcript 2026-11-27 15:06 local, catalogue reached 100% with no reported error). CI run 46066902951 passed lock generation, shell/syntax checks, prepare and core Lean smoke. Mathlib cache and Mathlib smoke were not included in that CI run. Resume after an interruption has not been tested.
