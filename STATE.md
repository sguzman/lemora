# State — 2026-11-27

Goal: prize-focused original mathematical research, reproducible Lean verification and eventual contribution to Left to Solve.

Prize queue: research/PRIZE_ROADMAP.md and research/prize-queue.json. Ten ordered candidates; #647, #7, #128, #64 and #470(i) parked; #1052 is lead, with owner-authorized parallel #32 research. Owner directed queue execution on 2026-11-27.

## Execution resumed — 2026-11-27

Owner paused research and clarified broad research autonomy, Lean formalization and LaTeX publication milestones. See research/RESEARCH_POLICY.md. #647 and #7 are parked after preliminary screening, not abandoned. #128, #64 and #470(i) have since been parked; #1052 is active. Owner explicitly resumed. Queue execution_paused=false; revised research-depth policy applies.

## Current checkpoint

- Bootstrap source: Nix shell, pinned OMA snapshot, derived Formal Conjectures pin,
  workspace wrapper, core and Mathlib smoke tests, research/submission guidance.
- Initial Nixpkgs SHA was rejected by GitHub HTTP 422. The intermediate 25.11 branch was superseded at the owner's request by nixos-26.05, reusing Aevral and IntegraX's exact locked revision 0dc498bfe49baeb18b0f9891e800b53bb2603193 and existing narHash. Local Nix shell subsequently succeeded using this lock; exact cache reuse is not measured.
- Lean/Lake currently managed through Nix-provided elan, using the upstream
  lean-toolchain file; full Nix-store packaging is not yet implemented.
- Erdős #647, #7, #128, #64 and #470(i) parked under authorized queue rotation; #1052 active for mathematical screening; no lease acquired, no external submission.
- Verification: initial CI failed at lock generation (run 46062008570); local setup failed at the same step. Replacement lock and lightweight setup passed CI and local browsing; see recovery checkpoint below.
- Lockfile: copied verified source metadata from Aevral's existing lock; validated by local shell setup and CI.
- Local setup target: x86_64 Linux, Arch/EndeavourOS; NixOS and aarch64 unverified.

## Next steps (ordered)

1. #7 final CI 46070945239 completed successfully, 12 tests passed; parked dossier evidence updated.
2. #128 parked after sustained research. Final run 46076669222 both Rust (40 tests) and Lean passed; preserve campaign review and revisit trigger.
3. #64 parked after final CI 46081974192 (both jobs passed). See problems/erdos-64/CAMPAIGN_REVIEW.md for results and revisit triggers.
4. #470(i) parked; final mathematical CI 46083669788 and manuscript CI 46083873915 passed. See problems/erdos-470/CAMPAIGN_REVIEW.md.
5. Active #1052: squarefree reconstruction Rust passed 17 tests. EXCEPTIONAL_BASINS.md compresses squarefree trees into exceptional smooth integer factors with strict ratio and external supply requirements; no absolute bound. Cut Lean failed typeclass cancellation; revised contradiction proof queued. Next: consolidate manuscript and assess parking; no full solution.
6. Pursue sustained research when credible, treating initial screening as a checkpoint rather than a hard cap. Reassess parked candidates; formalize and draft manuscripts at promising milestones. No external submissions or costs without approval.

No new mathematical solution or award. Remote research is independent of local setup.

## Low-bandwidth recovery — 2026-11-27

Local Nix shell succeeded; OMA full checkout failed with HTTP/2 reset and early EOF. The pinned OMA tree contains ~312 MB of file contents. Replaced checkout with hash-verified individual files (~3.63 MB total) and catalogue-only browse. Old partial checkout retained. Direct catalogue proofs only for lightweight checking; full submission checks and reductions require the official full repo. Formal Conjectures, Lean and Mathlib still need downloads; retries added, completed files reused where supported. Runtime: local browse succeeded (owner transcript 2026-11-27 15:06 local, catalogue reached 100% with no reported error). CI run 46066902951 passed lock generation, shell/syntax checks, prepare and core Lean smoke. Mathlib cache and Mathlib smoke were not included in that CI run. Resume after an interruption has not been tested.

## Mathlib network recovery — 2026-11-27

Owner's local log confirms Formal Conjectures and Lean 4.33.1 (544 MiB) installed; Lake's normal Mathlib clone failed repeatedly before compiled-cache download. Setup now prefetches all pinned dependencies shallowly over HTTP/1.1, stops on failed dependency, preserves existing checkouts and cache locations, and exposes `lemora deps`. Lake cache fetch no longer has an outer four-attempt loop. Existing workspace must remain intact. Git cannot resume a failed pack byte-for-byte. Script update corrected in commit 1d63331ca1ca25dd66ddbee624ffa1ff1441251c; full local setup and interruption recovery remain unverified. Research queue unchanged at that setup checkpoint.

## Local setup verified — 2026-11-27 18:31 CST

Owner terminal transcript confirms all nine pinned Lake dependencies were reused, Lean/Lake 4.33.1 reused, and Mathlib decompressed 8,689 already-cached files with zero downloads. Cache command completed successfully; core Lean smoke reported no axioms and Mathlib smoke reported only `propext`. Local setup acceptance passed on the owner's EndeavourOS host. Keep `.workspace/` and the Mathlib cache intact; no further setup required for these pins. Full upstream submission verification, other platforms and byte-level Git transfer resumption remain outside this verification. Research queue unchanged.

## Research continuation — 2026-11-27

- Continued the active #1052 campaign from its basin-compression milestone. Review found and corrected an overstatement: the even basin's strict bound gives at most `a` factors of 2, hence the other basins collectively contribute at least one to the total target `a+1`.
- Added `basin_two_adic_local_bound` and `basin_external_two_adic_supply` to `problems/erdos-1052/Reductions.lean`. `nix develop -c lemora lean problems/erdos-1052/Reductions.lean` completed successfully; all printed axioms are Mathlib/Lean standard axioms (`propext`, `Quot.sound`, `Classical.choice`). The basin decomposition/product is still not formalized.
- Fresh local Rust run: `nix develop .#search -c cargo test --locked --release --manifest-path problems/erdos-1052/search/Cargo.toml` — 18 passed, 0 failed. No CI run was performed.
- The manuscript source is saved at `problems/erdos-1052/paper/exceptional-basin-reduction.tex`; it is a draft, not compiled in this turn. The offline Nix paper-shell check could not reach the Lix daemon socket in this execution context; no dependencies were downloaded.
- Primary-source reread confirms Subbarao–Warren Theorem 3 fixes the 2-component exponent and Theorem 4 fixes the number of prime factors; neither gives a uniform bound. Next: test whether basin constraints force a parameter uniform enough to strengthen either theorem, then reassess whether #1052 remains active or should be parked. No full solution, novelty claim, or submission.
- Owner authorized #32 as parallel research in this same checkout. Its dossier is committed at `b7566b9`; the main little-o target has no verified reward direction (the historical $50 offer is for the O(log N) variant). That initial dossier scoped the Radomskii block-theorem audit, completed in the following entry.
- #32 proof-audit pass completed in `problems/erdos-32/BLOCK_AUDIT.md`: the reviewed v3 argument has no identified contradiction and proves only the `Omega(log X log log X)` lower bound. At the target scale the block length is below one; forcing `H=1` leaves more shifts than Lemma 3.1 can cover. Next: a bounded primary-literature pass for a distinct consequence of exact eventual coverage that bypasses this bottleneck. No computational search, formalization, or solution claim.
- #32 next literature pass completed in `problems/erdos-32/EXACT_COVERAGE_PASS.md` (commit `7b1be56`): Ruzsa's exact-coverage lower bound is weaker than Radomskii's; Kolountzakis/Ruzsa constructions leave exceptional integers. No separate estimate bypasses the `O(log X)` large-shift bottleneck. Next: inspect references/limitations around Radomskii Lemma 3.1 for a larger-shift covering input with compatible modulus and translation range.
- #1052 audited the E-Periodica primary OCR for H. A. M. Frey's *Über unitär perfekte Zahlen*, *Elemente der Mathematik* 33 (1978), p. 95. The readable theorem gives `m,r ≥144` and `N>10^440` under `3∤N`; its proof depends on every odd `p≡2 (mod 3)` component having even exponent. For `3|N`, LTE gives `v_3(N)=[m odd](1+v_3(m))+Σ(v_3(p_i+1)+v_3(a_i))` over odd-prime components `p_i≡2 (mod 3)` with odd `a_i`; their number is at most `m+1` by the 2-adic balance. This couples but does not uniformly bound the branch. The reference-product argument does not transfer as stated. Page image not visually checked; inequality glyphs remain OCR-derived. See `problems/erdos-1052/NO_THREE_BRANCH.md`. Next: test whether order/congruence constraints on other prime factors of these 3-sources sharpen the coupled basin budget; otherwise resume the general uniformity search. No new theorem, Lean result, finiteness claim or novelty claim.
