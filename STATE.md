# State — 2026-11-27

Goal: prize-focused original mathematical research, reproducible Lean verification and eventual contribution to Left to Solve.

Prize queue: research/PRIZE_ROADMAP.md and research/prize-queue.json. Ten ordered candidates; #647 remains active. Queue created at owner's request; activation of later candidates follows the roadmap when the owner directs the agent to execute the queue. No other campaign started by roadmap creation.

## Current checkpoint

- Bootstrap source: Nix shell, pinned OMA snapshot, derived Formal Conjectures pin,
  workspace wrapper, core and Mathlib smoke tests, research/submission guidance.
- Initial Nixpkgs SHA was rejected by GitHub HTTP 422. The intermediate 25.11 branch was superseded at the owner's request by nixos-26.05, reusing Aevral and IntegraX's exact locked revision 0dc498bfe49baeb18b0f9891e800b53bb2603193 and existing narHash. Local Nix shell subsequently succeeded using this lock; exact cache reuse is not measured.
- Lean/Lake currently managed through Nix-provided elan, using the upstream
  lean-toolchain file; full Nix-store packaging is not yet implemented.
- Selected Erdős #647 with owner approval; no lease acquired, no external submission.
- Verification: initial CI failed at lock generation (run 46062008570); local setup failed at the same step. Replacement lock and lightweight setup passed CI and local browsing; see recovery checkpoint below.
- Lockfile: copied verified source metadata from Aevral's existing lock; validated by local shell setup and CI.
- Local setup target: x86_64 Linux, Arch/EndeavourOS; NixOS and aarch64 unverified.

## Next steps (ordered)

1. Inspect pending Lean job 140745053265 in run 46070206641 and new modular test CI; record exact pins and axioms. Rust reference job passed four tests and scan to 10^6.
2. Pass 1 modular audit: reproduced 96 classes independently; see MODULAR_AUDIT.md. 55 closures/41 open reported but not independently proved. Prize specifically requires a witness.
3. Pass 2: audit constructive prime-cofactor finite-window approach and assess whether it can extend to a full witness. If no credible next step, park #647 under roadmap and activate #7. Do not repeat retired sieve lanes.
4. Explore computational frontier only if justified by a new method.
5. Apply prize roadmap checkpoint/rotation policy when executing the queue. Persist queue and dossier state.
6. Only when explicitly approved, follow live upstream submission protocol or contact award administrators.

Active dossier: problems/erdos-647/README.md and RESULTS.md. Owner authorized remote
research/CI while local setup downloads. No dependency on local setup for research.
No new mathematical result yet. Report prior work separately from our results.

## Low-bandwidth recovery — 2026-11-27

Local Nix shell succeeded; OMA full checkout failed with HTTP/2 reset and early EOF. The pinned OMA tree contains ~312 MB of file contents. Replaced checkout with hash-verified individual files (~3.63 MB total) and catalogue-only browse. Old partial checkout retained. Direct catalogue proofs only for lightweight checking; full submission checks and reductions require the official full repo. Formal Conjectures, Lean and Mathlib still need downloads; retries added, completed files reused where supported. Runtime: local browse succeeded (owner transcript 2026-11-27 15:06 local, catalogue reached 100% with no reported error). CI run 46066902951 passed lock generation, shell/syntax checks, prepare and core Lean smoke. Mathlib cache and Mathlib smoke were not included in that CI run. Resume after an interruption has not been tested.
