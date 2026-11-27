# Lemora

A Nix-first Lean 4 research lab for problems on [Left to Solve](https://lefttosolve.com).
The workspace is independent of the upstream submission repository.

## Start on Linux (Nix with flakes enabled)

```sh
git clone https://github.com/sguzman/lemora.git
cd lemora
nix develop -c lemora doctor
nix develop -c lemora prepare
nix develop -c lemora smoke
nix develop -c lemora setup
```

The last command downloads the pinned Mathlib cache and may require several GB of disk
space and a reliable connection. Re-running it reuses the local cache. No global
installer, npm, GitHub login, or problem lease is needed for this phase.
Nix supplies elan; elan downloads the exact Lean/Lake release declared by the
pinned Formal Conjectures checkout into .workspace/elan. This is deliberately
not yet a fully Nix-store-only Lean build. On NixOS, upstream release binaries
may need nix-ld or an FHS environment; the initial target is Arch/EndeavourOS.
Only x86_64 Linux is targeted by initial CI; aarch64 is unverified.

Nixpkgs uses the stable nixos-25.11 branch, resolved to an exact commit by flake.lock. Generate the lock with
`nix flake lock` if absent; commit the real lock, never invent hashes.

## Research loop

```sh
nix develop -c lemora catalog open | head -40
nix develop -c lemora brief PROBLEM_ID
nix develop -c lemora lean experiments/Example.lean
nix develop -c lemora check submissions/proofs/PROBLEM_ID.lean
```

See [problem selection](research/SELECTION.md), [state](STATE.md),
[agent instructions](AGENTS.md) and [submission protocol](research/SUBMISSION.md).
The catalog is a pinned snapshot; check current briefs and upstream status
before committing to a target. No lease or submission is automatic.

Local upstream checkouts and toolchain live under .workspace/ and are ignored.
Keep original notes, proof attempts and experiment results in this repo.
The official checker is the authority for candidate acceptance; a local Lean
compile alone does not establish a valid submission or a new mathematical result.
