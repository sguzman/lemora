# Lemora

A Nix-first Lean 4 research lab for problems on [Left to Solve](https://lefttosolve.com).
The workspace is independent of the upstream submission repository.

## Start on Linux (Nix with flakes enabled; nom for progress, or nix if nom is unavailable)

```sh
git clone https://github.com/sguzman/lemora.git
cd lemora
nom develop -c lemora browse
nom develop -c lemora catalog open
nom develop -c lemora prepare
nom develop -c lemora smoke
nom develop -c lemora setup
```

Browse needs only the pinned 3.6 MB catalogue; live briefs need no local catalogue or Lean. The old .workspace/oma checkout is left untouched and no longer used. Downloads are individually hash-checked, with retry and partial-file resume where the server supports it. Completed files are reused.

The last command downloads the pinned Mathlib cache and may require several GB of disk
space and a reliable connection. For an unreliable connection, run `nom develop -c lemora deps` first: each manifest-pinned dependency is fetched shallowly over HTTP/1.1, stopping after a failed fetch instead of repeatedly cloning full history. Re-running reuses completed dependencies and the existing Mathlib cache. Git cannot resume the incomplete pack itself. Do not delete `.workspace` or the Mathlib cache. Then run `nom develop -c lemora setup`. No global
installer, npm, GitHub login, or problem lease is needed for this phase.
Nix supplies elan; elan downloads the exact Lean/Lake release declared by the
pinned Formal Conjectures checkout into .workspace/elan. This is deliberately
not yet a fully Nix-store-only Lean build. On NixOS, upstream release binaries
may need nix-ld or an FHS environment; the initial target is Arch/EndeavourOS.
Only x86_64 Linux is targeted by initial CI; aarch64 is unverified.

Nixpkgs uses the stable nixos-26.05 branch, resolved to an exact commit by flake.lock. The committed lock reuses the exact Nixpkgs revision from Aevral and IntegraX. Do not update it unnecessarily.

## Research loop

```sh
nom develop -c lemora catalog open | head -40
nom develop -c lemora brief PROBLEM_ID
nom develop -c lemora lean experiments/Example.lean
nom develop -c lemora check submissions/proofs/PROBLEM_ID.lean
```

See the [prize research roadmap](research/PRIZE_ROADMAP.md) and [machine-readable queue](research/prize-queue.json), [problem selection](research/SELECTION.md), [state](STATE.md),
[agent instructions](AGENTS.md) and [submission protocol](research/SUBMISSION.md).
The catalog is a pinned snapshot; check current briefs and upstream status
before committing to a target. No lease or submission is automatic.

Local upstream files, checkouts and toolchain live under .workspace/ and are ignored.
All campaigns use problem-specific directories in this checkout and reuse this
existing .workspace, Lean toolchain and Mathlib cache. Do not create additional
worktrees, repositories, temporary checkouts or dependency installations.
Keep original notes, proof attempts and experiment results in this repo.
The lightweight checker supports direct catalogue proofs only. Reductions, newly formalized statements, and proofs of reduction steps require the full upstream checker and relevant data. The official checker is the authority for candidate acceptance; a local Lean
compile alone does not establish a valid submission or a new mathematical result.
