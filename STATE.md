# State — 2026-11-27

Goal: reproducible Lean research environment and eventual contribution to Left to Solve.

## Current checkpoint

- Bootstrap source: Nix shell, pinned OMA snapshot, derived Formal Conjectures pin,
  workspace wrapper, core and Mathlib smoke tests, research/submission guidance.
- Initial Nixpkgs SHA was rejected by GitHub HTTP 422. The intermediate 25.11 branch was superseded at the owner's request by nixos-26.05, reusing Aevral and IntegraX's exact locked revision 0dc498bfe49baeb18b0f9891e800b53bb2603193 and existing narHash. Local cache availability is unverified.
- Lean/Lake currently managed through Nix-provided elan, using the upstream
  lean-toolchain file; full Nix-store packaging is not yet implemented.
- No problem selected, no lease acquired, no external submission.
- Verification: initial CI failed at lock generation (run 46062008570); local setup failed at the same step. Replacement pin runtime verification pending.
- Lockfile: copied verified source metadata from Aevral's existing lock; runtime validation pending.
- Local setup target: x86_64 Linux, Arch/EndeavourOS; NixOS and aarch64 unverified.

## Next steps (ordered)

1. Check bootstrap CI on the 26.05 lock; fix failures without unnecessary lock updates.
2. Verify prepare, core smoke, Mathlib cache and Mathlib smoke. Record exact FC and Lean pins.
3. Audit candidate problems using the rubric in research/SELECTION.md. Present a shortlist
   distinguishing genuinely open mathematics from known-result formalization.
4. Select a problem with the owner; preserve exact statement, references and research plan.
5. Iterate on proof attempts, recording negative results and verified lemmas.
6. Only when explicitly approved, create/use an upstream fork and follow the live protocol.

Stop at a human decision or a verified completion; do not manufacture extra work.

## Low-bandwidth recovery — 2026-11-27

Local Nix shell succeeded; OMA full checkout failed with HTTP/2 reset and early EOF. The pinned OMA tree contains ~312 MB of file contents. Replaced checkout with hash-verified individual files (~3.63 MB total) and catalogue-only browse. Old partial checkout retained. Direct catalogue proofs only for lightweight checking; full submission checks and reductions require the official full repo. Formal Conjectures, Lean and Mathlib still need downloads; retries added, completed files reused where supported. Runtime and resume behavior pending CI/local verification.
