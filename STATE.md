# State — 2026-11-27

Goal: reproducible Lean research environment and eventual contribution to Left to Solve.

## Current checkpoint

- Bootstrap source: Nix shell, pinned OMA snapshot, derived Formal Conjectures pin,
  workspace wrapper, core and Mathlib smoke tests, research/submission guidance.
- Initial Nixpkgs SHA was rejected by GitHub HTTP 422 in local setup and CI. Replaced with stable nixos-25.11 branch; exact revision must come from a genuine generated lockfile.
- Lean/Lake currently managed through Nix-provided elan, using the upstream
  lean-toolchain file; full Nix-store packaging is not yet implemented.
- No problem selected, no lease acquired, no external submission.
- Verification: initial CI failed at lock generation (run 46062008570); local setup failed at the same step. Replacement pin runtime verification pending.
- Lockfile: pending genuine Nix generation and persistence.
- Local setup target: x86_64 Linux, Arch/EndeavourOS; NixOS and aarch64 unverified.

## Next steps (ordered)

1. Check bootstrap CI; retrieve and commit its generated flake.lock. Fix failures.
2. Verify prepare, core smoke, Mathlib cache and Mathlib smoke. Record exact FC and Lean pins.
3. Audit candidate problems using the rubric in research/SELECTION.md. Present a shortlist
   distinguishing genuinely open mathematics from known-result formalization.
4. Select a problem with the owner; preserve exact statement, references and research plan.
5. Iterate on proof attempts, recording negative results and verified lemmas.
6. Only when explicitly approved, create/use an upstream fork and follow the live protocol.

Stop at a human decision or a verified completion; do not manufacture extra work.
