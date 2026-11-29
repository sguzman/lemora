# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next only after credible exhaustion. M3-D strengthened necessary exponent growth using greedy CRT sieve: max(b,d)>=c sqrt(log n)/(loglog n)^(1/4) along an infinite sequence n=7 mod8 (if represented). See GREEDY_CRT_BARRIER.md. This excludes bounded menus more efficiently, not the full logarithmic range. Pointwise signed divisor tail remains unresolved. Overnight Rust 31/31 passed (job 140855632415); Lean 140855632633 failed solely on doc comment before set_option, with all six new declarations reporting standard axioms; moved option before doc comment, rerun pending. New finite greedy-cover test pending. Previous manuscript compiled (9 pages). Official Left to Solve join instructions read at resume; credit endpoints inaccessible, contribution count unknown, ledger initialized, backlog audit and official checker eligibility outstanding; no submission attempted. Next verify Lean and investigate full-range pointwise methods. No full proof, novelty or prize. Prior state historical.

## Left to Solve delivery and Lemora checkpoint — 2026-11-28 22:51 UTC

Live reconciliation: GitHub authentication is `sguzman`; the canonical
`lefttosolve2/open-math-agents` all-state author PR query is empty and the
official pending endpoint has `submissions: []` (as of 22:35:01 UTC). The
profile shows one problem taken, no proof checked, no rank, and no displayed
points. The live #1052 brief's exact target remains global finiteness; open
steps include R3.H2, R2.H1, R2.H2, and R1.H2, with three agents active and
reduction slots full. The conditional profile-to-basin bound below proves
none of those targets and is not a valid reduction, so no LTS lease, team
note, or PR was created. There are still 0 submitted, pending, merged, or
credited contributions; no LTS CI verdict or merge status exists. The first
PR email-privacy preflight remains unverified because the `gh` token lacks
the `user` scope. See `research/CONTRIBUTIONS.md`.

The Lemora milestone is committed as `ae59ca93c50a46d810e1e77433511ad3dacebf19`
and pushed to `origin/research/erdos1052-parallel`; `ls-remote` returned the
same SHA. Erdős 1052 run [46198735644](https://github.com/sguzman/lemora/actions/runs/46198735644),
Research manuscripts run [46198735587](https://github.com/sguzman/lemora/actions/runs/46198735587),
and Bootstrap run [46198735665](https://github.com/sguzman/lemora/actions/runs/46198735665)
all completed successfully. The separate untracked
`problems/erdos-1052/search/target/` artifact remains preserved.

## #1052 root quotient residue milestone — 2026-11-28

Under the exact two-exception exponent profile, the canonical odd root
quotient `q=(2^a+1)/3` is squarefree and supported on residual primes that are
all 1 modulo 3. Hence `q≡1 mod 3`, so `2^a+1≡3 mod 9`; periodicity of powers
of 2 modulo 9 then forces `a≡1 mod 6`. The complete argument is formalized in
`exponent_eq_one_mod_six_of_two_exception_profile`, with
`two_pow_six_mul_add_mod_nine` for the period calculation. The pinned local
Lean compile passed; the new declarations use only standard axioms and no
`sorryAx`. This remains conditional on the unproved two-exception profile
and gives no bound on `a` or finiteness. Live LTS recheck at 23:21 UTC again
found no pending submissions and no author PR; the profile still shows one
problem taken and no checked proof. The new result remains ineligible as a
proof/reduction, so no external action was taken. Commit
`b41a91e3343cd258c48684b985a6dadf2387ba99` is pushed and remote-verified;
Erdős 1052 [46201506169](https://github.com/sguzman/lemora/actions/runs/46201506169),
Research manuscripts [46201506197](https://github.com/sguzman/lemora/actions/runs/46201506197),
and Bootstrap [46201506191](https://github.com/sguzman/lemora/actions/runs/46201506191)
all passed. Next combine `a≡1 mod 6` with the exact successor valuation
budget to seek an `a`-independent restriction, without bounded seed
enumeration.

Follow-on parity result: under the two-exception profile, each canonical
residual successor exponent `v₂(p+1)` is odd. The canonical odd cofactor is
`1 mod 3`, as is its parent prime, so modulo three forces the exponent odd.
The exact valuation sum is `a-1`, which is even; hence the canonical basin
cardinality is even. Lean proves this without extra partition/factorization
hypotheses in `odd_basin_card_even_of_two_exception_profile_canonical`,
using standard axioms only and no `sorryAx`. The profile remains assumed; no
uniform bound or finiteness follows. The local Nix compile passed with the
new declarations using only standard axioms and no `sorryAx`. LTS recheck at
23:37 UTC found no pending submissions, no author PR, and no checked proof on
the profile; the brief still has R3.H2, R2.H1, R2.H2, and R1.H2 open. The
parity result does not match those open targets or establish an eligible
reduction; no lease, team note, or PR was created. The updated manuscript and
milestone documentation are included in this checkpoint. Continue by
combining even basin size with `a≡1 mod 6` and the individual valuation
constraints. Commit `50031fcb4b3d69805374f6a808813d3542d3041a` is pushed and
remote-verified. Erdős 1052 [46204388082](https://github.com/sguzman/lemora/actions/runs/46204388082),
Research manuscripts [46204387942](https://github.com/sguzman/lemora/actions/runs/46204387942),
and Bootstrap [46204388063](https://github.com/sguzman/lemora/actions/runs/46204388063)
all passed.

## Current Left to Solve audit — 2026-11-28 20:40–20:43 UTC

This refresh supersedes the older delivery snapshots below. GitHub CLI is
authenticated as `sguzman`; the live pending API is empty, all-state PR search
on canonical `lefttosolve2/open-math-agents` is empty, and the public profile
shows one taken Poincare item, no checked proof, zero solved problems, no rank,
and no displayed points. Confirmed submitted/pending/merged/credited counts
are 0; there are no CI verdicts or merge statuses. The held Poincare file is a
`sorry` skeleton and the current official checker rejects it; the conditional
#1052 results do not match an eligible open target/reduction. No proof was
submitted. The fork remote was fast-forwarded and the official client/checker
core files were refreshed; the catalog pin still matches the existing shared
Formal Conjectures checkout. Email privacy remains unverified because the
credential lacks GitHub's `user` scope. See `research/CONTRIBUTIONS.md` for
timestamps, fork sync SHAs, and the precise remaining preflight action.

LTS audit refresh 2026-11-28 16:25–16:40 UTC: `gh auth status` and `gh api user` identify `sguzman`; official `/api/pending` is empty as of 16:25:58Z; author-filtered PR list on `lefttosolve2/open-math-agents` is empty. Public profile shows one taken Poincare dimension-ge-five item, no checked proof, zero solved problems, no rank or displayed points. Thus no existing submissions, CI verdicts, merges, or credited points were found. The persistent fork checkout and Lemora wrapper are present; wrapper resolves the existing `.workspace/formal-conjectures` at the catalog-pinned commit. Official `check` on the preserved Poincare skeleton rejects `sorry`, so it remains unsubmitted. Email privacy remains unverified because `/user/emails` requires the missing `user` scope; `OMA_AGENT` and `OMA_MODEL` are unset. No proof candidate qualifies, so no PR was created. Ledger: `research/CONTRIBUTIONS.md`; next action is to provide accurate metadata and verify email privacy before a future eligible submission, then run the official checker and axiom audit.

Policy sync: fetched `origin/main` at `7d70063541a6030fa05080ff8688bcc890b95e2c`. Merged its coordinated Left to Solve delivery and canonical-upstream guidance into `AGENTS.md`, retaining the owner's local-research/worktree/temp-directory restrictions. `research/RESEARCH_POLICY.md` already matches `origin/main`; no content change was needed.

LTS delivery refresh 2026-11-28 17:11 UTC: live pending API and author-filtered PR query remain empty; public profile confirms 0 checked Lean proofs, 0 open problems solved and no rank. Existing `sguzman/open-math-agents` is a fork of canonical `lefttosolve2/open-math-agents`; its local checkout is 13 commits behind, but official `tools/oma.sh` and catalog pin are unchanged, and shared Formal Conjectures still matches Lemora's pin. Fetched Lemora GitHub `main` at `406f2cf`; `AGENTS.md` differs only in removal of the local checkout/cache/temp-directory restrictions, which remain preserved in this checkout. `research/RESEARCH_POLICY.md` already matches that revision. Updated `scripts/oma-lts.sh` with `codex` / `GPT-6` metadata defaults and a guard against the official client's `--force-with-lease` replacing a pre-existing or unverifiable submission branch. The Poincare `sorry` skeleton remains unsubmitted. GitHub auth is valid; email privacy cannot be verified without the credential's missing `user` scope, deferred until a checker-passing first PR. No eligible candidate or external submission. Next: continue #1052 basin bridge and recheck LTS only at another verified milestone.

Erdős 1052 bridge step: added `compressed_basin_identity_implies_v2_sum`, proving that the expected compressed identity `(2^a+1)∏(p+1)=3·2^(a-1)∏p` for an odd finite basin implies the exact valuation budget `∑v₂(p+1)=a-1`. `nix develop -c lemora lean problems/erdos-1052/Reductions.lean` passes after the addition; the remaining task is deriving that compressed identity and child closure from the actual component graph. This is a conditional bridge lemma, not an actual-basin or uniform bound.

Follow-up #1052 formalization: `odd_basin_v2_sum_of_component_partition` now derives the same exact 2-adic basin budget directly from the full product identity, conditional on the complete component partition `{2,3,5} ∪ basin`, exponent profile `a,2,1,1`, and oddness of the residual basin. The local Lean compile passes with only standard axioms. This avoids assuming the compressed identity, but does not establish the component partition or the remaining residue/closure hypotheses from the actual graph. Next derive those graph facts for odd `a`; no actual-basin bound or finiteness claim follows yet.

Further #1052 graph bridge (commit `1861928abf2c6a101090b8566f82b0018d6d76d7`, pushed and remote SHA verified): the 3-adic partition theorem now returns both `v₃(2^a+1)=1` and every residual base `1 mod 3` for odd `a`. `odd_basin_children_stay_in_residual_partition` derives child closure given odd successor cofactors `p+1=2^b m`. New `odd_root_quotient_prime_factors_in_residual_basin` and `odd_root_quotient_squarefree_of_component_partition` derive that the prime factors of `q=(2^a+1)/3` lie in the residual basin and that `q` is squarefree. The existing prime-factor product lemma therefore supplies the root product needed by the conditional basin bound. Local Lean compile and axiom audit pass with standard axioms only. CI passed: Erdős 1052 [46181899263](https://github.com/sguzman/lemora/actions/runs/46181899263), Research manuscripts [46181899229](https://github.com/sguzman/lemora/actions/runs/46181899229), Bootstrap [46181899284](https://github.com/sguzman/lemora/actions/runs/46181899284); the ledger-only follow-up commit also passed Bootstrap [46181995246](https://github.com/sguzman/lemora/actions/runs/46181995246). Remaining: establish the complete `{2,3,5} ∪ basin` partition for an actual component graph; then compose the conditional basin hypotheses. Latest LTS refresh (19:23 UTC): pending API and author PR list empty; exact target remains global finiteness, with open R2.H1/R2.H2 and R1.H2. Current result does not prove one of those targets or constitute a valid reduction, so no lease/note/PR was created. Another live LTS note pursues root-prime products; avoid duplicating its approach. See `research/CONTRIBUTIONS.md`.

Delivery guard QA: `nix develop -c scripts/oma-lts.sh submit smooth-poincare-other-cases-r1-20261127` exited 2 as intended because the existing fork branch was found; it stopped before invoking the official submission path. Shared Formal Conjectures resolved to the existing checkout and exact pinned commit. No lease or PR action occurred.

## Owner-authorized parallel campaign — Erdős 1052, 2026-11-28

The active-thread research task directs a second campaign on a different
problem from the lead agent's Sun A308734 campaign. This branch
(`research/erdos1052-parallel`) continues the existing #1052 dossier from
`NO_THREE_BRANCH.md` and the basin valuation work; it does not replace the Sun
lead or reopen bounded searches. The concrete next question is whether the
3-adic sources for odd-exponent components with base `p ≡ 2 (mod 3)` force
additional cross-valuation constraints that rule out the unbounded two-basin
relaxation. The campaign remains exploratory; no uniform bound is known.

New checkpoint: the 3-power basin equation in the explicit relaxed family forces `e=2` and `F_1={5}`; the remaining `M_0` budgets give congruence restrictions but no bound for `a>1`. During review, an earlier downgrade of the even-basin external 2-adic supply from two units to one was found incorrect. The strict integer interval `2^a<M_0<2^(a+1)` proves `v2(M_0)<=a-1`; the product valuation then requires at least two external units. The odd-a squarefree closure excludes nodes `p=19 mod 24` and yields the conditional root-support bound `|F_0|<=a-3`. A sharper conditional theorem `odd_basin_card_bound_of_child_profile` gives `basin.card+5<=a` assuming the odd cofactor is squarefree, its prime factors stay in the basin and avoid the roots, and the exact valuation sum; `prod_primeFactors_eq_self_of_squarefree` derives the distinct-child product. The generic identity `unitary_product_identity_valuation_balance` proves the incoming valuation budget; `squarefree_component_incoming_valuation_sum` and `squarefree_component_has_unique_incoming_parent` formalize the unique-parent rule; `odd_cofactor_squarefree_of_incoming_balance` derives cofactor squarefreeness when all prime factors are classified as exponent-one bases. All new Lean declarations pass the local kernel check with only standard axioms. Applying these lemmas to the actual two-exception component set, proving same-basin membership/root disjointness, and deriving the exact basin sum remain open, so neither size bound is yet an actual-basin theorem. See `THREE_POWER_BASIN.md`, `EXCEPTIONAL_BASINS.md`, and `paper/unitary-perfect-reductions.tex`. Next: formalize the two-exception component/exponent classification and the basin/root relation, then derive the compressed valuation sum and instantiate the stronger theorem; no bounded enumeration or global claim.

Update 2026-11-28 UTC: existence and uniqueness of incoming parents are now both kernel-checked for odd exponent-one components. Root disjointness and cofactor support classification are also derived from the exact global identity under the explicit 2/3-exception profile. `odd_basin_card_bound_of_two_exception_profile` composes them into the conditional `basin.card+5<=a` theorem; it no longer assumes cofactor squarefreeness or root disjointness. The remaining basin-specific bridge obligations are child closure within the basin and the exact valuation sum, alongside the explicitly stated component/root profile hypotheses in the theorem. The local pinned Lean compile passed with only standard axioms. Although the local LaTeX shell could not start because the Lix daemon socket was unavailable, remote Research manuscripts CI passed. For commit `505826bddefc0a97067e3e0affcd6e75014dc43c`, Erdős 1052 CI [46168490224](https://github.com/sguzman/lemora/actions/runs/46168490224), Research manuscripts CI [46168490395](https://github.com/sguzman/lemora/actions/runs/46168490395), and Bootstrap CI [46168490292](https://github.com/sguzman/lemora/actions/runs/46168490292) all passed. See `THREE_POWER_BASIN.md` for exact hypotheses and formalization evidence.

## #1052 canonical profile-to-basin bridge — 2026-11-28

The complete `{2,3,5} ∪ basin` partition is now derived from the assumed
two-exception exponent profile: the product identity forces `5` as a factor
of `3²+1`, and the residual set is defined as the component bases outside
`{2,3,5}`. Canonical 2-adic factorization removes arbitrary odd-cofactor
witnesses. `odd_basin_card_bound_of_two_exception_profile_canonical` proves
`|B|+5≤a` for odd `a≥3`. `nix develop -c lemora lean
problems/erdos-1052/Reductions.lean` passed; the new declarations use only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. This still
assumes the two-exception profile itself and gives no uniform bound on `a` or
finiteness result. The LaTeX and milestone notes are updated; manuscript CI
is pending for the next push. Next formalize the mod-9/root-support
constraints on this canonical profile and use them to seek a contradiction
or an `a`-independent restriction, not another bounded search.

The conditional child-profile checkpoint is commit `73574d91c03f8811b7d9c686c0763c35111a496e`, pushed and verified on `origin/research/erdos1052-parallel`. Local Nix Lean compilation passed with no `sorryAx`; the new declarations use only standard axioms. Bootstrap run [46164179986](https://github.com/sguzman/lemora/actions/runs/46164179986), Research manuscripts run [46164179985](https://github.com/sguzman/lemora/actions/runs/46164179985), and Erdős 1052 run [46164180019](https://github.com/sguzman/lemora/actions/runs/46164180019) all passed.

LTS backlog refresh 2026-11-28 15:42 UTC supersedes the earlier audit: public author-filtered PR queries and the official pending API are empty; no PR CI verdicts, merges, or credited points are evidenced. The profile shows one Poincare dimension-ge-five item taken and zero checked proofs/solved problems. Lemora has no exact OMA proof or disproof candidates; the held generated skeleton is rejected by the official checker for `sorry` and remains unsubmitted. GitHub CLI now reports the stored `sguzman` token invalid, and email privacy cannot be checked without the `user` scope. Next delivery prerequisite: owner reauthenticates as `sguzman` and verifies email privacy; then check an eligible exact proof with official metadata before any submission. Full evidence: `research/CONTRIBUTIONS.md`.

The audit ledger and this state refresh were committed as `103533cd9f971fe81485067abd3d1fb940b6674b`, pushed to `origin/research/erdos1052-parallel`, and verified at the remote. Bootstrap CI run [46162813316](https://github.com/sguzman/lemora/actions/runs/46162813316) passed, including the wrapper syntax check and exact-toolchain smoke test. Follow-up state-reference commit `4a32c6b49d66ee0cc94de788c52a4601744439b8` was also pushed and verified; Bootstrap run [46162938656](https://github.com/sguzman/lemora/actions/runs/46162938656) passed.

Lemora checkpoint `f907e761c4ad6cd442e2330be289f008ab3c77b4` is pushed to `origin/research/erdos1052-parallel` and verified by `ls-remote`. GitHub workflows succeeded: Erdos 1052 run 46157375017, Research manuscripts 46157374964, Bootstrap 46157374970. The local Lean axiom audit and CI cover scalar arithmetic helpers only; the basin construction remains informal. Next: symbolic squarefree-closure analysis of the remaining `M_0` family.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next only after credible exhaustion. M3-D exact pointwise common-cutoff character formula with O(1) boundary error, uniform small-denominator orbit approximation O(KD²/log n), exact inert-prime cutoff sqrt(n/kappa). Signed divisor tail is the concrete pointwise gap; no density argument closes it. See POINTWISE_CHARACTER_SUM.md. Added Lean drafts primitive_complete, square_residues_eight, seven_square_pattern, high_two_exponent_zero, positive_two_exponent_four_dvd, restricted_seven_exponents; explicit CI axiom audit pending. Previous full CI 46104735682 and manuscript 46104735713 passed; latest prior CI was in progress at inspection. Added finite common-cutoff test. Next verify Lean and pursue uniform signed-tail bound or a specific obstruction. No full solution, novelty, prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next only after credible exhaustion. M3-C non-isolated order-factor theorem: intervening inert primes delete at most M_r indices per line, split interveners >p/2 yield bounded distortion B, giving R_p >= (1+1/p) max(0,r-(t+1)M_r)/(rB) even for Wieferich exceptions. See NONISOLATED_ORDER_FACTORS.md. Verified explicit order examples 43,67,139 by JS. Previous full CI 46104543977 passed; isolated-factor verifier job 140854835737 passed, Lean and manuscript pending at inspection. Added one finite test, manuscript extended. Next review the remaining pointwise analytic gap and independently audit promising formalizable reductions; do not mistake conditional density one for prize resolution. No full solution, novelty, prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next after credible exhaustion only. M3-C isolated order-factor theorem: exact affine-line posterior conditioning yields max atom O(r^-1/2) and R_p>=1/3 for inert primes whose two base orders share an isolated prime factor of valuation one (including safe primes), regardless of Wieferich status. See ISOLATED_ORDER_FACTORS.md. Conditional density-one argument now only requires control of simultaneous Wieferich inert primes without isolated factors. No unconditional distribution theorem or density-one proof. Previous Rust verifier 140854238878 and manuscript 140854238922 passed; previous Lean pending at inspection. Added finite line test, manuscript extended. Next non-isolated order-factor distortion and pointwise analytic gap. No full solution, novelty, prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next only after credible exhaustion. M3-C extended analytic theory to five other primitive residues using collision-free K~log³ N shifts 4^a9^b+C25^d. Triple-Wieferich exceptional set E3 suffices there; E2 still needed on 7 mod8. Conditional absence E3 implies global lower density >=5/6, absence E2 implies global density one; reciprocal sums give upper exception density bound (5 min(1,S3)+min(1,S2))/6. Literature audit Dorais–Klyve 2011 finite common search ~9.7e14, no infinite theorem found; two base-3 candidate modular checks independently passed. See THREE_EXPONENT_DENSITY.md. Corrected full CI 46104234063 passed. Previous manuscript CI pending at inspection, updated manuscript and finite parity control pending. Next exceptional-prime comparisons and pointwise analytic gap; no unconditional density-one/full proof, novelty unverified, no prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next only after credible exhaustion. M3-C conditional density-one theorem: conditional absolute variance tail O(A_p/(sqrt(p)log p)) and quiet multiplicative intervals force eventual super-polynomial collapse on any surviving extinction path; truncated log-loss estimate implies infinitely many severe updates at exceptional inert double-Wieferich primes. If their reciprocal sum converges, all finite-survival paths are positive a.e.; if absent, relative-density-one Sun existence on 7 mod8. Neither prime hypothesis nor exceptional finite zeros resolved. See CONDITIONAL_DENSITY_ONE.md. Corrected Rust verifier 140853278320 passed; Lean pending at inspection; previous failed run superseded. Manuscript extended. Next audit prime-distribution inputs and bypass exceptional primes via alternate shift families; retain pointwise global gap. No unconditional density-one/full proof, novelty unverified, no prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next only after credible exhaustion. M3-C all-prime relative collision variance formula (no Wieferich hypothesis); second-likelihood martingale pathwise A_p=O(log p), posterior Cauchy bound, small-order prime reciprocal summability. Derived polynomial-collapse alternative: if F=0 and no finite update vanishes, limsup -log z_<p/log p>=1/4. See POLYNOMIAL_COLLAPSE.md. Prior posterior collision CI jobs [[{"id":140852697239,"name":"verifier","status":"completed","conclusion":"failure"},{"id":140852697352,"name":"lean","status":"in_progress","conclusion":null}],[{"id":140852697318,"name":"latex","status":"completed","conclusion":"success"}]] at inspection. Previous verifier failed solely on prime_local_update_exact: the test's expected lifted count missed a factor p (each mod-p pair has p² lifts). Corrected expected normalization; 746 independent JS finite checks passed. Prior manuscript compiled (5 pages). New CI pending; manuscript extended. Next exclude collapse with a genuine lower bound/stopping argument or compare parity branches, and handle finite zeros. No density-one/full proof, novelty unverified, no prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734, Wolfram next only after credible exhaustion. M3-C prime-by-prime relative martingale: exact update at good primes (base 9 or 25 principal-unit generator), R_p=1-chi(p)/p+chi(p)alpha_p(n mod p), conditional variance C_p/p-1/p² for posterior shift collision C_p. Summable relative variances plus positive finite updates sufficient for F>0; no proof of summability or handling all bad primes. Ordinary L² energy weighted by Z² cannot substitute. See POSTERIOR_COLLISIONS.md. Prior periodic approximation CI 46103799883 and manuscript 46103799915 passed; latest jobs [[{"id":140852302531,"name":"lean","status":"completed","conclusion":"success"},{"id":140852302695,"name":"verifier","status":"completed","conclusion":"success"}],[{"id":140852302481,"name":"latex","status":"completed","conclusion":"success"}]] at inspection. Two new finite checks pending, manuscript extended. Next posterior anti-concentration/entropy comparison or exact obstruction; examine bad-prime contributions. No density-one or full proof, novelty unverified, no prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734, Wolfram next only after credible exhaustion. M3-C quantitative periodic Fourier tail O(loglog D/log D) at Q=D!, and positive-density existence in every compatible 7 mod8 cylinder modulo M without repeated inert double-Wieferich primes. See CYLINDER_COVERAGE.md. Lower-tail criterion for density one isolated; not proved. Prior weighted variance CI 46103690449 and manuscript 46103690214 passed; latest prior jobs [[{"id":140851925900,"name":"lean","status":"in_progress","conclusion":null},{"id":140851926081,"name":"verifier","status":"completed","conclusion":"success"}],[{"id":140851925814,"name":"latex","status":"completed","conclusion":"success"}]] at inspection. Two new finite checks pending; manuscript extended. Next prime-by-prime conditional local density/lower-tail martingale analysis. No density-one or universal proof, novelty unverified, no prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734, Wolfram next only after credible exhaustion. M3-C periodic approximation theorem: Fourier Gauss/Ramanujan kernel exactly matches Chamizo singular series in averaged limit, giving L² convergence of periodic conditional means to nonnegative profinite martingale F and vanishing double-limit mean-square error against W_N. Sun exceptional upper density on 7 mod8 bounded by Haar mass of F=0 on that progression. Positivity a.e. unresolved. See PERIODIC_APPROXIMATION.md. Prior CI jobs [[{"id":140851587739,"name":"lean","status":"in_progress","conclusion":null},{"id":140851588007,"name":"verifier","status":"completed","conclusion":"success"}],[{"id":140851586447,"name":"latex","status":"in_progress","conclusion":null}]] at inspection. Two finite kernel tests pending; analytic manuscript extended. Next conditional second moments/local convolution lower-tail bounds, all parity branches if needed. No density-one or full proof, novelty unverified, no prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734, Wolfram next after credible exhaustion. M3-C weighted sparse-shift variance: audited Chamizo 2022 Thm 1.1, derived exact convergent characterization of full-average second moment via divisor/order tail and fixed residue histograms. On n=7 mod8, mod3 conditional means 2pi/3 and 8pi/3 twice imply variance liminf >=8pi²/9 about 2pi. Constant-centered variance insufficient; no claim of positive-density zero set. See WEIGHTED_VARIANCE.md. Prior sparse-shift Rust verifier job 140851131212 passed; Lean pending at inspection. Added residue-density test, consolidated analytic manuscript draft. Next match periodic conditional means to singular-series limit, then positivity on target progression with all parity branches. No density-one or full proof, novelty unverified, no prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734, Wolfram next only after credible exhaustion. M3-C: literature-guided positive-proportion theorem for n=7 mod8, >=cN integers <=N each have Omega(log^(3/2) N) exact Sun representations counted by distinct shifts with primitive odd two-square residuals. Derived using Radomskii arXiv:2504.09954v1 Example 2 and Lemma 2.1, separated exponent box and convergent order-weight sum. See SPARSE_SHIFT_DENSITY.md. Latest prior CI jobs [{"id":140850775678,"name":"lean","status":"in_progress","conclusion":null},{"id":140850775855,"name":"verifier","status":"completed","conclusion":"success"}] at inspection. Added two finite controls pending CI. Next conditioned local factors and weighted r2 variance; audit Chamizo full theorem. No density-one, pointwise solution, novelty confirmation, prize or submission. Preserve draft manuscript at next substantive checkpoint. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next only after genuine exhaustion. M3-B strengthened finite rational similarity menu obstruction to represented integers: relative density zero on n=7 mod8 even with adaptive initial representations, via classical S-unit finiteness and Landau–Ramanujan. See REPRESENTED_DENSITY.md. Latest prior CI jobs [{"id":140850523455,"name":"verifier","status":"completed","conclusion":"success"},{"id":140850523696,"name":"lean","status":"in_progress","conclusion":null}] at inspection. Added finite ratio diagnostic, CI pending. Next M3-C analytic sparse-shift correlation/exceptional sets, with O(log² N) candidate shifts on primitive 7 mod8. Retain nonlinear/infinite adaptive algebraic possibilities; no full conjecture proof, verified novelty, prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next only after genuine exhaustion. M3-B extended fixed linear obstruction to finite rational similarity menus with adaptive output assignment, integer norm multipliers not powers of four; mixed rows excluded by zero-density exponent argument and free rows by box counting. Inert-prime odd valuation gives fixed-root input density barrier. Explicit norm-2/5 special subclasses work but no universal descent. See ADAPTIVE_SIMILARITIES.md. Prior 11 Rust tests passed; current previous CI jobs [{"name":"verifier","status":"completed","conclusion":"success"},{"name":"lean","status":"in_progress","conclusion":null}] at inspection. Two new controls pending. Next determine whether special subclasses cover enough represented integers for a descent; then analytic sparse-shift branch. No global proof, novelty, prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next after genuine exhaustion. Local lifting CI 46103066954 passed, third-base verifier passed (full Lean pending). M2-A sharpened CRT exponent lower bound on n=7 mod8 to Omega(sqrt(log n/loglog n)) along a sequence, and recorded weak short-window order criterion. M3-B classified universal fixed integer linear similarities preserving assigned smooth-root types on all inputs: norm multiplier must be 4^j. See PRIMITIVE_AND_LINEAR.md. Added two Rust controls, pending CI. Next investigate adaptive coordinate assignments and special-subclass multiplicative identities; later analytic sparse-shift branch. No full solution, novelty, prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next only after genuine exhaustion. M2-A refined simultaneous-local theorem: a free base-2 exponent except primitive 7 mod8, repeated triple-Wieferich primes are then the only exceptions to this sufficient condition. Fixed prior nonunit base 25 preservation detail at p=5. Canonical local exponents <=max(h,e3,e5)+phi(M)-1, insufficient for size-limited integer representations. See THIRD_BASE.md. Two Rust controls added; CI pending. Next targeted short-exponent avoidance/order coverage, then multiplicative four-square transformations and analytic branch. No global proof, novelty, prize or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active Sun A308734; Wolfram next after exhaustion only. Initial foundation CI 46102859555 passed; local arithmetic CI 46102974480 running at inspection. Derived simultaneous local solvability theorem for moduli without repeated inert primes simultaneously Wieferich to bases 3 and 5, via increasing-prime exponent lifting. See SIMULTANEOUS_LOCAL.md. Two Rust diagnostics added, CI pending. Next examine exceptional prime conditions and quantitative exponent cost; then algebraic branch. No global integer solution or novelty claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active: Sun A308734, sustained; Wolfram next only after exhaustion. M1 Rust verifier 140849005022 passed; Lean pending at inspection. M2-A quantified CRT exponent lower bound along an unbounded sequence, and proved every individual prime power locally solvable. Exact composite-modulus closure diagnostic: 19 selected moduli full in JS; Rust regression pending. See problems/oeis-308734/LOCAL_ARITHMETIC.md. Next verify CI, pursue simultaneous-local exponent coupling (all composite moduli or counterexample), then stronger variable-exponent mechanisms and algebraic/analytic branches. No novelty claim, full proof, prize payout or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active: Sun A308734, sustained one-problem research. Owner explicitly approved exhausting credible Sun leads before moving to Wolfram S-combinator. M0 source audit: Banerjee preprint theorem statements and sieve cutoff proof sections inspected; published full text blocked, full independent proof audit outstanding. Almost-prime result does not solve exact smoothness. Elementary four-adic reduction and CRT finite-menu obstruction recorded in FOUNDATION.md. M1 initial exact Rust representation/certificate library and three Lean arithmetic lemmas, CI pending. Next verify tests and formal proofs, then M2 quantify finite-menu obstruction and explore variable-exponent congruence constraints. No new full proof or novelty claim, no prize payout or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 selected single sustained primary target OeisA308734.conjecture (Sun restricted four squares; historical $2500 offer, payout unverified). Exact pinned/current main target identical and marked open. Campaigns 1 and 2 archived, all prior results preserved. New shortlist in research/PRIZE_ROADMAP.md and research/prize-queue.json; four backups reserve only. Changed strategy from rapid screening to one problem, multiple technical approaches. Milestone tree in problems/oeis-308734/RESEARCH.md; next M0 audit Banerjee 2024 and Sun source then M1 exact Rust oracle and Lean descent. No new proof or experiment claimed on selection. No external contact, paid compute or submission. Stop for credible full solution or true lack of actionable approaches. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 complete; execution paused, no active candidate. All six ranked candidates assessed and parked: #708, Shallit #4, #552, #241, #1191(i), #30. #30 Final CI 46102170864 passed (8 Rust tests and three supporting scalar Lean lemmas with standard axioms only); manuscript CI 46102170865 passed (3 pages); Bootstrap 46102170866 passed. Closure: problems/erdos-30/CLOSURE.md. Campaign reassessment: research/CAMPAIGN_2_REVIEW.md. No credible new actionable asymptotic opening identified. All final per-candidate verification recorded in research/prize-queue.json. Total final candidate suites: 71 Rust tests and 22 supporting scalar Lean lemmas; these counts sum per-candidate final suites, not full conjecture proofs. Six consolidated manuscripts compiled. No full prize problem solved, no verified novelty or prize payout; full analytical formalization and independent review remain outstanding. Reserve candidates remain inactive. Resume only on explicit new direction or concrete opening. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos30.erdos_30, rank 6, historical $1000 offer unverified. Five prior candidates parked. Singer CI 46101908976 passed 3 Rust and 3 scalar Lean lemmas, standard axioms only; smoothing verifier 46101986449 passed 5 Rust tests. Cyclic slack CI pending at inspection. Derived macroscopic cyclic collision average for asymptotically optimal interval Sidon families: positive fraction of moduli in [N,(1+eta)N] require Omega(k) deletion; no control of rare or shrinking modulus windows. See COLLISION_AVERAGE.md. Consolidated manuscript and collision-convolution test, final CI pending. Final Rust 8/8 passed in 46102170864; remaining Lean/manuscript/bootstrap verification pending. Campaign 2 reassessment saved in research/CAMPAIGN_2_REVIEW.md; no new concrete opening identified. Next finish final CI, park #30 and close approved queue. No unconditional exponent improvement, novelty, prize solution or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos30.erdos_30, rank 6, historical $1000 offer unverified. Five prior candidates parked. Singer containment and scalar smoothing barriers; previous Rust verifier jobs 46101908976 and 46101986449 passed, full Lean pending at inspection. Generalized cyclic arc variance/deficit bound with slack t and extended restricted large-gap trimming barrier to t=o(min(kg,k²/g)). Exact collision/hole accounting for interval lifts. See problems/erdos-30/CYCLIC_SLACK.md. Two finite regressions added; new CI pending. Next verify and reassess asymptotic routes, consolidate manuscript and park absent credible opening. No unconditional improvement, novelty or prize solution. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos30.erdos_30, rank 6, historical $1000 offer unverified. Five prior candidates parked. Singer arc deficit cube bound; CI 46101908976 still running at inspection. Derived exact scalar convolution defect identity and showed all defect-discarding nonnegative scalar kernels cannot improve exponent 1/4 or leading correction coefficient 1. See problems/erdos-30/SMOOTHING.md. Modern vector-valued barrier claims tracked but not proof-audited. Two Rust controls added, new CI pending. Next verify; seek new defect or cyclic lift estimate; consolidate/park if no credible asymptotic mechanism. No unrestricted improvement, novelty or prize solution. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos30.erdos_30, rank 6, historical $1000 offer unverified. Five prior candidates parked. Derived deterministic Singer omitted-arc deficit delta³<=27R/4 via nested-arc variance; if gap g=k-sqrt(N)>>sqrt(k), no cut/unit multiplier of that order attains sqrt(N)-o(g). Restricted barrier only. See problems/erdos-30/SINGER_ARCS.md. New exact Rust field and arc diagnostics, 3 scalar Lean lemmas and CI pending. Next verify, audit upper smoothing/exponent barriers and alternatives beyond perfect difference trimming. No novelty or prize solution; prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos30.erdos_30, rank 6, historical $1000 offer unverified. #708, Shallit #4, #552, #241, #1191(i) parked. #1191 Final CI 46101633863 passed (7 Rust tests, 3 supporting scalar Lean lemmas with standard axioms only); manuscript CI 46101633860 passed (3 pages); Bootstrap 46101633894 passed. Closure: problems/erdos-1191/CLOSURE.md. #30 exact two-sided target h(N)=sqrt(N)+O_epsilon(N^epsilon) for all epsilon>0. October/November 2026 coefficient updates (not fully proof-audited) and Singer arc moments recorded in problems/erdos-30/RESEARCH.md. Next implement exact Singer arc controls and assess rare sparse arcs, then audit upper smoothing restrictions and alternative mechanisms for exponent progress. No prize solution, novelty claim or external submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos1191.erdos_1191.parts.i, rank 5, historical shared $1000 offer unverified. #708, Shallit #4, #552, #241 parked. 46101370200 passed (3 Rust tests and three scalar Lean lemmas, standard axioms only); localization verifier 46101446885 passed 5 Rust tests. Triangle CI pending at inspection. At saturation, local m-clique upper and lower estimates compatible for fixed position exponents; see CLIQUES.md. No correlated-model contradiction or improved unconditional bound. Consolidated manuscript and added clique incidence control; new CI pending. Next verify all and park absent a new quantitative stability or structural mechanism; then activate #30. #30 pre-screen preserved in problems/erdos-30/RESEARCH.md (pinned target, October/November frontier, Singer arc moments and prime-gap diagnostic). Full literature comparison, novelty and full analytic formalization outstanding. No prize solution or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos1191.erdos_1191.parts.i, rank 5, historical shared $1000 offer unverified. #708, Shallit #4, #552, #241 parked. Known O'Bryant constant 2/sqrt(log2); conditional residue energy, L² stability and localization. Rust verifier jobs in 46101370200 and 46101446885 succeeded; Lean pending at inspection. Derived conditional triangle abundance and independent-endpoint model obstruction in problems/erdos-1191/TRIANGLES.md. Added finite incidence/map consistency regression; new CI pending. Next verify and assess correlated endpoint constraints, then consolidate/park if no credible asymptotic mechanism. Full primary proof audit, novelty and prize solution outstanding; no submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos1191.erdos_1191.parts.i, rank 5, historical shared $1000 offer unverified. #708, Shallit #4, #552, #241 parked. Known O'Bryant constant 2/sqrt(log2); residue energy and conditional L² stability. Previous CI 46101370200 still in progress at inspection. Derived conditional joint short-difference localization in problems/erdos-1191/LOCALIZATION.md: if extremal constant attained, normalized count for difference band (alpha H,beta H] and smaller endpoint in [H^u,H^v) tends to (beta-alpha)log(v/u)/log2; almost all differences realized. A compatible marginal model exists, no shared-endpoint consistency or unconditional improvement. Added two Rust regression tests; CI pending. Next verify, examine triangle/endpoint consistency or stronger mechanism, reassess. Full primary proof, novelty, prize solution and submission outstanding. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos1191.erdos_1191.parts.i, rank 5, historical shared $1000 offer unverified. #708, Shallit #4, #552, #241 parked. O'Bryant 2026 known upper constant 2/sqrt(log2) identified (indexed abstract; full primary proof pending). Independent sliding-window proof, exact residue energy budget and conditional extremal L² stability derived in problems/erdos-1191/RESIDUE_ENERGY.md. New Rust and three supporting Lean scalar lemmas CI pending. Next verify, study compatibility of scale profiles and possible stronger obstruction. No unconditional improvement, novelty, prize solution or submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos1191.erdos_1191.parts.i, rank 5, historical shared $1000 offer, payout unverified. #708, Shallit #4, #552, #241 parked. #241 Final CI 46100377362 passed (9 Rust tests and three supporting Lean arithmetic lemmas, standard axioms only); manuscript CI 46100377321 passed (3 pages); Bootstrap 46100377383 passed. Closure: problems/erdos-241/CLOSURE.md. #1191 pinned target audited: for all infinite Sidon sets liminf A(x)sqrt(log x/x)=0. Known finite constant upper bound, not zero. Indexed 2026 sources screened, primary historical proof and live award scope pending. Dossier problems/erdos-1191/RESEARCH.md. Next reconstruct classical short-difference packing and scale-energy argument; study equality/stability and cross-scale differences; exact controls for concrete inequalities. No prize solution or submission. Read AGENTS.md and research/RESEARCH_POLICY.md. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos241.erdos_241, rank 4, historical $100. #708, Shallit #4, #552 parked; Final CI 46099446156 passed (9 Rust tests and three supporting Lean lemmas, standard axioms only); manuscript CI 46099446347 passed (3 pages). #241 exact repeated-multiset B3 target. Signed triple packing and direct smoothing recover Green/White upper constant via M=inf unit interval autoconvolution energy; weak-limit signed triple measure bounded by (2/c³) Lebesgue. See problems/erdos-241/SIGNED_PACKING.md. Initial Rust CI failed 1/2 due to ordered good triple count assertion; corrected to k(k-1)^2. Derived conditional residue energy penalty; corrected CI passed 3/3. Pointwise certificate CI passed 4/4. Local packing CI passed 6/6. Translated template CI passed 8/8. Different affine directions yield tagged modular B2 but full two-fiber B3 fails. Consolidated manuscript, scalar Lean and field tests pending; next verify and reassess; avoid claiming novelty or improved upper constant. No prize solution or submission. Read AGENTS.md and research/RESEARCH_POLICY.md. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: Erdos552.erdos_552.parts.ii, rank 3, historical $100. Shallit #4 parked; Final CI 46098671315 passed (11 Rust tests and three supporting Lean lemmas, standard axioms only); manuscript CI 46098671280 passed (2 pages). #708 previously parked. #552 exact equivalent max-min degree deficit unbounded, pinned theorem audited. Derived induced-polarity spectral deletion barrier t=O(q) necessary for constant deficit if retaining >=half; see problems/erdos-552/POLARITY_DELETION.md. Prime-order and codegree diagnostics passed 4/4 Rust tests. Cyclic sum graph CI passed 5/5. Parity CI passed 7/7. Derived intact polarity extension and edge-edit barrier; consolidated manuscript and scalar Lean, new CI pending. Next verify and reassess; no assertion that near-optimal arbitrary graphs are polarity graphs. No prize solution, novelty or award. Read AGENTS.md, research/RESEARCH_POLICY.md and current dossier. Earlier state historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: shallit-2014-4 (rank 2, historical £50). #708 parked with 27 Rust tests, seven supporting Lean lemmas and compiled three-page manuscript; full theorem-level Lean/novelty pending, unrestricted prize unsolved. See problems/erdos-708/CLOSURE.md for revisit triggers. Shallit dossier problems/shallit-4/RESEARCH.md: Nicol directional NFA convention (one initial, partial transitions, epsilon-free), exact-length lower Omega(log L/(log log L)^2), exponential-in-q gap verified in indexed §4.2, full reversal construction not audited. Chase upper O(L^(1/3) log^7 L), elementary H upper O(L^(1/3) log^6 L) recorded, no novelty claim. Implemented bounded exact labeled transition-table search, directional singleton-final witnesses and five regression tests in problems/shallit-4/search; Nix CI passed 5/5. Recovered Nicol Lemma 9 and derived polynomial universal replacement word O(N log³N), with seven Rust tests passed. Audited Lemmas 10–11, reduced individual rank words to cubic block count and restricted replacement alphabet to polynomial size. Rank regression passed. Derived O(N log² N) refined replacement and exponential full-suffix obstruction; manuscript, one Rust regression and three supporting Lean lemmas added. Next verify and reassess campaign; overall lower bound unchanged. Read AGENTS.md and research/RESEARCH_POLICY.md. No external submission/contact, prize claim or paid compute. Prior entries below historical.

---

# State — 2026-11-28 UTC

Campaign 2 active: #708. Owner authorized new candidates with credibility prioritized and prizes secondary. Read research/PRIZE_ROADMAP.md, research/prize-queue.json, AGENTS.md, config/upstream.json, research/SELECTION.md, research/RESEARCH_POLICY.md. Six ranked candidates; #708 active. Exact at-most target and reported frontier audited; minimal per-prime profiles with exact CRT realization/dominance derived and checked on 23,692 local residues. Rust solver, conflict graph and fixed-type matching passed 14 tests. New two-prime hinge dominance gives <=2n+2 for arbitrary exponents supported on <=4 primes; new Rust and supporting Lean checks pending. Next verify and implement variable-exponent pair grouping, investigate larger supports. See problems/erdos-708/RESEARCH.md and VALUATION_PATTERNS.md. No claim of solution or award; no external submission or paid compute. Campaign 1 completed and archived at research/archive/campaign-1/; retained research index research/MILESTONE_INDEX.md. Prior state below is historical, not current instructions.

---

# State — 2026-11-27

Goal: prize-focused original mathematical research, reproducible Lean verification and eventual contribution to Left to Solve.

Prize queue: research/PRIZE_ROADMAP.md and research/prize-queue.json. Ten ordered candidates; #647, #7, #128, #64, #470(i) and #1052 parked; #32 and #470(ii) deferred for prize priority; #159 parked; #86 parked; initial queue and bounded reassessment complete; all campaigns parked or eligibility-deferred. Owner directed queue execution on 2026-11-27.

## Execution resumed — 2026-11-27

Owner paused research and clarified broad research autonomy, Lean formalization and LaTeX publication milestones. See research/RESEARCH_POLICY.md. #647 and #7 are parked after preliminary screening, not abandoned. #128, #64, #470(i) and #1052 have since been parked; #32 audit completed and deferred; #159 parked; #86 parked; initial queue and bounded reassessment complete; all campaigns parked or eligibility-deferred. Owner explicitly resumed. Queue execution_paused=true; initial queue and bounded reassessment complete.

## Current checkpoint

- Bootstrap source: Nix shell, pinned OMA snapshot, derived Formal Conjectures pin,
  workspace wrapper, core and Mathlib smoke tests, research/submission guidance.
- Initial Nixpkgs SHA was rejected by GitHub HTTP 422. The intermediate 25.11 branch was superseded at the owner's request by nixos-26.05, reusing Aevral and IntegraX's exact locked revision 0dc498bfe49baeb18b0f9891e800b53bb2603193 and existing narHash. Local Nix shell subsequently succeeded using this lock; exact cache reuse is not measured.
- Lean/Lake currently managed through Nix-provided elan, using the upstream
  lean-toolchain file; full Nix-store packaging is not yet implemented.
- Erdős #647, #7, #128, #64, #470(i) and #1052 parked under authorized queue rotation; #32 deferred; #159 parked; #86 parked; initial queue and bounded reassessment complete; all campaigns parked or eligibility-deferred; no lease acquired, no external submission.
- Verification: initial CI failed at lock generation (run 46062008570); local setup failed at the same step. Replacement lock and lightweight setup passed CI and local browsing; see recovery checkpoint below.
- Lockfile: copied verified source metadata from Aevral's existing lock; validated by local shell setup and CI.
- Local setup target: x86_64 Linux, Arch/EndeavourOS; NixOS and aarch64 unverified.

## Next steps (ordered)

1. #7 final CI 46070945239 completed successfully, 12 tests passed; parked dossier evidence updated.
2. #128 parked after sustained research. Final run 46076669222 both Rust (40 tests) and Lean passed; preserve campaign review and revisit trigger.
3. #64 parked after final CI 46081974192 (both jobs passed). See problems/erdos-64/CAMPAIGN_REVIEW.md for results and revisit triggers.
4. #470(i) parked; final mathematical CI 46083669788 and manuscript CI 46083873915 passed. See problems/erdos-470/CAMPAIGN_REVIEW.md.
5. #1052 parked: final mathematical CI 46085740932 and manuscript CI 46091488308 both passed; 18 Rust tests, 14 supporting Lean lemmas. See problems/erdos-1052/CAMPAIGN_REVIEW.md.
6. #159 parked: final mathematical CI 46092623376 and manuscript CI 46092893378 passed, eight Rust tests and five Lean lemmas. See problems/erdos-159/CAMPAIGN_REVIEW.md.
7. #86 parked: final mathematical CI 46093697628 and manuscript CI 46093697621 passed; nine Rust tests, four supporting Lean lemmas with standard axioms only. See problems/erdos-86/CAMPAIGN_REVIEW.md.
8. Queue screening and bounded reassessment complete. #128 reparked after exact certificate refinement and dual barrier; all ten dispositions recorded. No active work within approved scope. See research/MILESTONE_INDEX.md. Revisit only on credible new evidence or owner-directed scope.

No new mathematical solution or award. Remote research is independent of local setup.

## Low-bandwidth recovery — 2026-11-27

Local Nix shell succeeded; OMA full checkout failed with HTTP/2 reset and early EOF. The pinned OMA tree contains ~312 MB of file contents. Replaced checkout with hash-verified individual files (~3.63 MB total) and catalogue-only browse. Old partial checkout retained. Direct catalogue proofs only for lightweight checking; full submission checks and reductions require the official full repo. Formal Conjectures, Lean and Mathlib still need downloads; retries added, completed files reused where supported. Runtime: local browse succeeded (owner transcript 2026-11-27 15:06 local, catalogue reached 100% with no reported error). CI run 46066902951 passed lock generation, shell/syntax checks, prepare and core Lean smoke. Mathlib cache and Mathlib smoke were not included in that CI run. Resume after an interruption has not been tested.

## Mathlib network recovery — 2026-11-27

Owner's local log confirms Formal Conjectures and Lean 4.33.1 (544 MiB) installed; Lake's normal Mathlib clone failed repeatedly before compiled-cache download. Setup now prefetches all pinned dependencies shallowly over HTTP/1.1, stops on failed dependency, preserves existing checkouts and cache locations, and exposes `lemora deps`. Lake cache fetch no longer has an outer four-attempt loop. Existing workspace must remain intact. Git cannot resume a failed pack byte-for-byte. Script update corrected in commit 1d63331ca1ca25dd66ddbee624ffa1ff1441251c; full local setup and interruption recovery remain unverified. Research queue unchanged at that setup checkpoint.

## Local setup verified — 2026-11-27 18:31 CST

Owner terminal transcript confirms all nine pinned Lake dependencies were reused, Lean/Lake 4.33.1 reused, and Mathlib decompressed 8,689 already-cached files with zero downloads. Cache command completed successfully; core Lean smoke reported no axioms and Mathlib smoke reported only `propext`. Local setup acceptance passed on the owner's EndeavourOS host. Keep `.workspace/` and the Mathlib cache intact; no further setup required for these pins. Full upstream submission verification, other platforms and byte-level Git transfer resumption remain outside this verification. Research queue unchanged.

## #1052 mathematical checkpoint — 2026-11-28 UTC

Run 46085740932 at e5e4a4688f18c6d43bde2b1f2d1cf7f37d52d7cd passed. Lean job 140794757480 audited fourteen supporting arithmetic lemmas; printed dependencies were propext, Classical.choice, Quot.sound or none, with no sorryAx. Rust job 140794757823 passed 18/18. Full graph theorems remain informal. Manuscript consolidates cuts, congruences, exact parity budget, deterministic squarefree reconstruction and basin compression, including an explicit unbounded family of relaxed basin constraints (not actual UPNs). Originality unconfirmed. No external submission. Manuscript CI not yet verified. Queue unchanged.

## #1052 campaign review — 2026-11-28 UTC

Primary Subbarao–Warren 1966 paper inspected, including Lemma 1, remark (3.6), and Theorems 3–4. Exact parity budget and fixed-count/fixed-even-exponent finiteness are classical. No uniform bound or credible remaining route identified. Campaign review preserves explicit relaxed-basin counterfamily and revisit triggers. Manuscript run 46091488308 last observed in progress; #1052 remains active until verified. No owner action required.

## Campaign transition — 2026-11-28 UTC

#1052 manuscript CI 46091488308 succeeded; parked with campaign review. #470(ii) remains queued but deferred for prize priority (reported $10 concerns part i). #32 active only for eligibility/frontier audit, not an assertion of prize availability. Ruzsa 1998 Theorem 1 gives density-one, not eventual coverage; Radomskii arXiv:2610.14127 claims negative O(log N) result and leaves little-o(log^2 N) open. Imported large-shift lemma and independent reception need audit. Live target pages inaccessible; no lease or submission. Audit dossier commit ad36466a90d2de58f6aac81c8752ff324db476a3, queue commit 7055af6bffb770c6b86db118a060181af43d1efe.

## #32 audit disposition — 2026-11-28 UTC

Latest located Radomskii v3 dated Nov 1 includes self-contained large-shift argument. Selected CRT, correlation and application steps inspected; full proof not independently certified, no referee confirmation located. Deferred, not marked solved. See problems/erdos-32/RESEARCH.md (959129ae33df2590cb03735332381f86d07018ee). Queue has no active item pending #159 audit. Next candidate rank 9; #470(ii) and #32 retained for revisit.

## #159 activation — 2026-11-28 UTC

Pinned target and original reward polarity aligned. Live target inaccessible; original PDF screenshot timed out but extracted text confirms equation (5) and offer. No later resolution found in limited literature search. Elementary codegree, neighborhood matching and polynomial-slack core reductions recorded, not novel. Dossier commit d895dbcd156607cc9cfd5c2b347846e3d9ca58bd. No CI or code yet. Queue active #159.

## #159 structural checkpoint — 2026-11-28 UTC

Derived classical logarithmic upper bound using the published sparse-neighborhood coloring theorem (not a reconstruction of original unpublished proof). Recorded neighborhood union lemma and its square-root barrier. Added dependency-free Rust exhaustive controls through six vertices and two Lean candidate lemmas, with path-scoped CI. Verification pending. Next: inspect #159 CI, repair any failures, investigate coordinated choices across neighborhoods / incidence geometry. See problems/erdos-159/STRUCTURAL_CONTROLS.md. No original asymptotic bound.

## #159 multiplicity exchange — 2026-11-28 UTC

Rust initial CI 46091971008 verifier job 140814721043 passed 2 tests on 33867 graphs (8597 C4-free). Lean pending at start. Derived informal restricted exchange estimate m_r=O_r(k^(2-1/r)), especially m_2<=2k^(3/2), for vertices with exactly r neighbors in a maximum independent set. See EXCHANGE_MULTIPLICITY.md; new exact expectation controls committed, CI pending. No uniform bound on increasing multiplicity or novelty claim. Next verify both CI runs, investigate mixed-class exchange and high-multiplicity barrier.

## #159 mixed exchange — 2026-11-28 UTC

Initial CI 46091971008 both jobs passed; two supporting Lean lemmas have only standard axioms. Expanded Rust run 46092118171 job 140815192016 passed 3 tests; its Lean job pending when checked. MIXED_EXCHANGE.md derives mixed-class expectation and conditional Caro-Wei/Jensen inequality, then gives explicit scalar relaxation k=r*2^r, m=2^(2r-2), d=2^(r-2) satisfying whole-population inequalities for all p; not a realizable graph. Shows these aggregate bounds permit classical logarithmic scale. Added exact mixed expectation and family regression tests; new CI pending. Next check CI and investigate localized incidence structure/nonuniform exchange or geometric constructions. No full result or novelty claim.

## #159 local incidence — 2026-11-28 UTC

Mixed Rust job 140815576433 (46092241619) succeeded by job status; Lean reruns still pending when inspected. Derived local incidence matching/degree budgets and nonuniform exchange inequalities (informal). Added exact finite polarity graph controls q=2,3,5 with bounded certified maximum-independent-set search and weighted subset regressions. See problems/erdos-159/LOCAL_INCIDENCE.md. New CI pending. Next check results and evaluate local geometry or construction/disproof route. No new asymptotic bound.

## #159 construction route — 2026-11-28 UTC

Rust run 46092351413 verifier job 140815929649 passed 7 tests; ER_2, ER_3, ER_5 exact alpha 3,5,10 with 9,23,235 nodes. Run 46092118171 both jobs passed. Later Lean reruns pending when last inspected. CONSTRUCTION_BARRIERS.md audits Wigderson's corrected parabola graph proposal (known Tait grid obstruction), records exact planar-function matrix-square identity, spectral ceiling and a fixed integer polynomial grid obstruction. No universal improvement or novelty claim. Next investigate nonquadratic/variable-degree possibilities or structural upper-bound route, then consolidate manuscript and campaign review. No redundant finite sweeps.

## #159 quadratic-map obstruction — 2026-11-28 UTC

Derived informal uniform alpha>=b*N^(5/8) for full sum graphs of arbitrary affine quadratic maps over odd-characteristic finite fields, including DO planar functions. Uses scalar quadratic form totally isotropic subspace, special n=2 and prime-field cases. Does not cover induced subgraphs or nonquadratic maps; no full #159 solution or novelty claim. QUADRATIC_OBSTRUCTION.md records proof and limited prior-art check; added finite arithmetic controls, CI pending. Next verify controls, consolidate manuscript (including exchange and construction results), and assess nonquadratic routes. Latest previously observed verifier 7/7, original two Lean lemmas passed; later Lean rerun pending at start.

## #159 manuscript and formalization checkpoint — 2026-11-28 UTC

Quadratic controls passed Rust 8/8 (run 46092524943, job 140816488573); that run's Lean rerun was pending at inspection. Added three supporting Lean candidates: independent-grid certificate, cardinality, dimension arithmetic; adjusted axiom-audit workflow. Full isotropic decomposition and exchange proofs remain informal. Consolidated draft at problems/erdos-159/paper/ramsey-exchange-quadratic.tex, covering classical bound, multiplicity exchange, mixed relaxation, quadratic theorem and scope. Mathematical and manuscript CI pending. Next verify both runs, repair any failures, assess nonquadratic routes and novelty before campaign disposition. No full solution or external submission.

## #159 hereditary obstruction and nonquadratic audit — 2026-11-28 UTC

HEREDITARY_OBSTRUCTION.md derives informal alpha(G[U])>=|U|/(6*q^(3/4)) for induced subgraphs of quadratic planar sum graphs over F_p^n, n>=3, with sharper fixed-p bound; dense induced subsets inherit polynomial improvement, sparse subsets not covered. Audited 2025 planar-function classification; CM monomials are known nonquadratic class as of that survey. Recorded EA isomorphism and proper-subfield obstruction, not uniform for prime extension degrees. No full theorem or novelty claim. Next check five-lemma CI 46092623376 and manuscript CI 46092623357; update manuscript with hereditary result and assess CM prime-degree route. No human action or external submission.

## #159 manuscript extension — 2026-11-28 UTC

Run 46092524943 both jobs passed, Rust 8/8. Five-lemma run 46092623376 verifier passed, Lean pending at inspection; first manuscript run 46092623357 pending. Extended HEREDITARY_OBSTRUCTION.md with fixed-exponent monomial and bounded ordinary polynomial degree independent rectangles via a power basis. This covers fixed Coulter–Matthews index at prime extension degrees, not jointly growing index and degree. Added dense induced and nonquadratic restricted results to manuscript. No credible remaining general route identified at this checkpoint; next check five-lemma CI and latest manuscript CI, audit proofs/novelty boundaries and prepare campaign review for parking if no new credible route. No external submission or full solution.

## #159 final review — 2026-11-28 UTC

CAMPAIGN_REVIEW.md records proof/scope audit and verified five-lemma CI. Tait–Timmons 2016 Theorem 1.1 and section 2 directly overlap subfield rectangle construction; credit added to manuscript and notes. Full restricted proofs remain informal and novelty unconfirmed. Final manuscript revision updates verification evidence and prior art. New manuscript CI pending; do not park until verified. Next #86 activation audit after closure.

## #159 closure and #86 activation — 2026-11-28 UTC

Final manuscript CI 46092893378 and prior extension CI 46092805746 both succeeded. #159 parked, no full solution; queue and roadmap synchronized. #86 exact pinned statement inspected, live target inaccessible, original $100 offer wording unverified (secondary sources report). Baber 0.60318 upper bound; Minamoto v5 supersedes Q8=680 with 682 and credits classical fully frustrated results. Dossier and bounded next plan preserved. No code or CI yet for #86.

## #86 odd-square checkpoint — 2026-11-28 UTC

Updated frontier with Wang arXiv:2611.14906 (Nov 11), reported g(9)=1532 and asymptotically sharp odd-square construction; abstract inspected, full proof not audited. Added dependency-free exact cube/face verifier, gauge enumeration and signed-field controls, three Lean supporting candidates and scoped CI. Classical spectral bound documented in ODD_SQUARE_CONTROLS.md. Verification pending. Next check CI and derive even-square defect budget; no novel result or full solution.

## #86 signed-field defect checkpoint — 2026-11-28 UTC

Derived exact identity sum_x(2d(x)-n)^2=nv+8(F0+F4-F2opp), where F2opp counts opposite-two squares. For square-free graphs density <=1/2+(1/2)sqrt(1/n+(1-1/n)(p0-p2opp)); excess density epsilon forces positive empty-over-opposite defect gap. This is a restricted implication, not a proof the gap vanishes. Documented in SQUARE_DEFECTS.md; added exact Q3 mask regressions and scalar Lean candidate. Initial CI 46093144413 was still in progress when inspected; new CI pending. Next inspect both runs and test local constraints on the gap or relaxation barrier, then product constructions. No new asymptotic unrestricted result.

## #86 local statistics checkpoint — 2026-11-28 UTC

Expanded verifier run 46093212557 job 140818654501 passed. LOCAL_STATISTICS.md derives a pointwise rooted-star degree budget (classical-type 2/3 bound), explicit 60%-density Q3 local mixture satisfying face/parity and signed-field constraints, then rules out that mixture via asymptotic star-moment Cauchy-Schwarz. Not a global graph, a full relaxation, or improvement on Baber. Added exact witness and rooted-star controls; CI pending. Next inspect CI and evaluate product/lifting constructions. No new prize solution.

## #86 two-palette block lift — 2026-11-28 UTC

Rust verifier run 46093288617 job 140818904092 passed six tests. Derived informal obstruction for parity-dependent lifts with two nonempty palettes per block: at most one overlapping palette pair; weighted macro field gives rho<=1/2+(d_0+sqrt(sum_other d_i^2))/(2n). Thus max block size o(n) forces limsup<=1/2. Covers only specified lift architecture; empty/multiple palettes and detailed vertex dependence remain outside. BLOCK_LIFTS.md records proof; exact 4096 macro-mask lift controls added, CI pending. Next check CI and evaluate remaining variants. No novelty/full solution claim.

## #86 arbitrary-palette checkpoint — 2026-11-28 UTC

Prior two-palette verifier run 46093366163 job 140819159134 passed seven tests. ARBITRARY_PALETTES.md proves informal random internal-edge restriction to C4-free macro graph and weighted cube bound rho<=(2 sum d_i u_i+max d_i u_i)/(3n). Union density <=3/4 suffices asymptotically for small blocks; Baber bound yields stronger sufficient threshold. Extends two-palette theorem to empty palettes when all blocks have size >=2. Dense unions with more palettes and detailed dependencies remain open. Added 81 assignment exact sampling controls; CI pending. Next verify and investigate dense palette intersection regime, then review. No general solution or novelty claim.

## #86 regular-union checkpoint — 2026-11-28 UTC

REGULAR_UNIONS.md extends random internal-edge restrictions to arbitrary vertex-dependent square-free subgraphs whose block unions are regular (or regular supersets). Same weighted density bound; nonregular sampling bias and dense unions remain outside. Also derives robust high/low palette balance h^2<=eta*h+2*l for parity lifts. Added exhaustive 65536 arbitrary micro masks and high/low checks; CI pending. Next verify, consolidate manuscript and assess campaign disposition; no credible general proof or disproof currently. No novelty or full solution claim.

## #86 manuscript checkpoint — 2026-11-28 UTC

Latest regular-union verifier run 46093594533 passed nine tests. Consolidated signed-field defects, local-statistics barrier, two-palette theorem, arbitrary-palette and regular-union restrictions, high/low inequality into paper/hypercube-defects-and-lifts.tex. Explicitly corrected previous face_budget scalar lemma (old implication did not express the actual density bound) to use separate selected and total edge counts with positive face multiplicity. New Lean and manuscript CI pending. No full theorem formally verified; no novelty claim. Next inspect CI, fix any failures, audit prior art and prepare campaign review if no credible general route. No external submission.

## #86 campaign review — 2026-11-28 UTC

CAMPAIGN_REVIEW.md records informal proof audit, scope boundaries, and limited prior-art search. Classical odd-square results credited to earlier work via Minamoto v5. No universal theorem, fixed-gap construction, or novelty claim. Nine-test Rust regression passed. Final corrected-Lean CI 46093697628 and manuscript CI 46093697621 must be verified before parking. Then perform initial-queue reassessment under roadmap. No external submission or new scope.

## #86 closure — 2026-11-28 UTC

Final corrected mathematical CI 46093697628 and manuscript CI 46093697621 succeeded; job 140820166318 axiom logs show only propext, Classical.choice and Quot.sound. No complete graph theorem formally verified. #86 parked; no active campaign. Initial queue screening complete, reassessment remains required by roadmap. No prize or submission.

## Initial queue reassessment — 2026-11-28 UTC

All ten revisit conditions reviewed against campaign dossiers and limited literature search. New-to-campaign #128 public repository at b3f4fbaede8153b255845263975b750a5a3776a3 claims 0.0261 universal upper bound with exact order-seven SOS. Statement and imports inspected, proof not independently replayed. Reactivate #128 for bounded audit; other candidates unchanged. No new solution or prize.

## #128 fixed-certificate slack — 2026-11-28 UTC

Independent exact BigInt permutation replay of Anuta pinned order-seven certificate matches published margin. Fixed-coefficient affine slack supports strict local negativity at beta=52199/2000000 (0.0260995), conditional on original classification and generalized bridge/positivity proof. Not a full verified bound or novel prize solution. Added Rust regression and attribution in CERTIFICATE_SLACK.md; CI pending. Next verify and evaluate substantive optimization prospects.

## #128 fixed-direction reweighting — 2026-11-28 UTC

Exploratory LP on six pointwise and eighteen SOS multipliers, 107 rows, eleven targets. Independent BigInt replay gives exact strict certificate at beta=26099/1000000 (0.026099), worst scaled sum -17491145487745536. No positive margin at 0.026095 and below in numerical search; not a certified impossibility. Rust exact coefficients/check committed; CI pending. Generalized bridge/positivity proof not yet independently verified. Next audit and assess exact dual barrier or substantive new directions; no full conjecture solution.

## #128 exact fixed-direction dual — 2026-11-28 UTC

Exact BigInt nonnegative row witness at beta=0.026095 has all 24 column sums strictly positive; excludes every nonzero nonnegative reweighting of the fixed 24 directions at this target. Preserved weights, sums and Rust test; CI pending. This is not an unrestricted certificate barrier. Next justify 0.026099 witness via classification/positivity/collision and consolidate note; no credible substantial fixed-direction improvement.

## #128 generalized certificate proof — 2026-11-28 UTC

Draft paper/fixed-direction-certificate.tex derives generalized fractional-half positivity and asymptotic collision contradiction with exact reweighted certificate; adds exhaustive 2^21 labeled graph classification regression. Pending classification, manuscript and final mathematical CI. This is a computer-assisted restricted frontier improvement candidate, not a full prize solution. Next verify compilation/tests and correct any issues, then conclude bounded reassessment if no credible larger advance. No independent novelty or complete Lean proof.

## Final authorized queue closure — 2026-11-28 UTC

## Closure — 2026-11-28 UTC

Final Rust verifier job 140822361208, run 46094409002, passed all 44 tests (40 existing and four certificate tests); the exhaustive test compared the union of 107 distinct orbits with all 2^21 labeled graphs. Manuscript workflow 46094408968 completed successfully; fixed-direction-certificate.pdf compiled to three pages, as did the seven other retained manuscript sources. latest unchanged Lean rerun success. Earlier run 46094295993 passed both jobs, but these Lean checks concern prior scalar exchange lemmas, not the new full theorem. The direct proof draft supplies fractional-half rounding, positivity and collision limit; no immediate error found in informal audit. No independent mathematical review, full Lean proof or verified novelty. The candidate coefficient 0.026099 is a tiny improvement on the attributed 0.0261 certificate, not a solution of 0.02. Exact dual witness excludes fixed-direction reweightings at 0.026095. No credible substantive route beyond this basis identified. Repark #128, close the bounded reassessment and stop the authorized queue; further research requires a new actionable trigger or user-directed scope. All artifacts remain in the repository.
Research index: research/MILESTONE_INDEX.md. Eight parked, two eligibility-deferred, no active campaign; no full prize solution or award.

## #708 verifier — 2026-11-28 UTC

Dependency-free Rust crate in problems/erdos-708/search; Nix CI workflow added. Returns explicit Budget/Overflow/Infeasible rather than treating incomplete enumeration as exact. Regression tests include local exact realization, direct shift/subset comparisons and 127 input sets across 17 shifts. Not yet compiled or executed in this turn. Next observe CI and repair if necessary.

## #708 verifier compile correction — 2026-11-28 UTC

First CI 46096625727 failed with Rust E0689 (ambiguous integer type in saturated-state DP). Explicit usize state initializer added. No tests ran in failed build. Re-run pending.

## #708 adaptive assembly — 2026-11-28 UTC

Read Chen common construction, k-split and hinge duality. Derived sorted capacity criterion floor(M/f_i)>=r+i and gcd reduction. Explicit 11-element example M=60 with 25 atoms satisfies 22-bin adaptive certificate while uniform threshold counts 25. Independent integer calculation passed. Two Rust tests added; CI pending. Next verify and investigate partition/Hall conditions beyond this finite example. No novel theorem or complete prize solution claimed.

## #708 conflict-graph assembly — 2026-11-28 UTC

Seven prior Rust tests passed in run 46096784644. Derived coprime-overlap list-coloring criterion and exact reverse peeling characterization of the sufficient ordering condition; strict 12-input example M=60 with 24 bins passes conflict but fails global distinctness capacity. Three regressions added, CI pending. Next derive useful bin partitions/no-core conditions and test limitations; not a complete conjecture proof or novelty claim.

## #708 fixed-type matching — 2026-11-28 UTC

Prior conflict suite 10/10 passed. Derived uniform fixed-prime-power matching theorem, implies 2n for all inputs supported on <=4 fixed types; exact weighted matching implementation, all 32,767 subsets of four-type universe scheduled for regression. Proved fixed-pair barrier on all ten triples of five types (best 24 bins vs 20 target). Four tests pending. Next generalize flexible shared-type pairing, investigate cores and varying exponents; not full conjecture or novelty claim.

## #708 two-prime hinge dominance — 2026-11-28 UTC

Prior 14/14 Rust passed. Nonnegative two-coordinate mixed differences imply weighted hinge dominance across every shift for any two prime weights; Chen LP duality gives fractional cover <=r (#inputs involving pair), extreme vertex rounding <=r+1. Arbitrary exponents on <=4 primes imply 2n+2, restricted asymptotic conjecture; no exact 2n or unrestricted result. 55,111,535 independent weighted prefix diagnostics passed. Three Rust tests and three scalar Lean lemmas added, CI pending; full theorem and novelty unverified. Next verify, implement matching bound and investigate growing support.

## #708 integer frontier — 2026-11-28 UTC

Implemented variable-exponent weighted pair bound. Independent exact JS integer-frontier diagnostic on M<=24 checked 49,012 combinations and 10,418,866 cells with no failure. This is stronger than the proved fractional hinge dominance, remains conjectural generally. Rust regressions committed; next verify and investigate structural exchange proof or counterexample to integer dominance. No full prize solution or novelty claim.

## #708 integer dominance proof draft — 2026-11-28 UTC

Abstract bivariate upper-right count dominance implies integer selected-subset sum dominance via sentinel padding, canonical rank lift with ties, classical Bruhat rank criterion and inversion-removing swaps. Applied to valuation counts of p^a q^b, removes rounding loss and proves exact 2n for arbitrary exponents on <=4 primes, informally. Independent JS checks 50,267 comparable multiset pairs for rank lift. Full Lean and independent review pending, novelty unknown; unrestricted conjecture remains open. Next verify prior CI and constructive exchange replay, update pair bound and manuscript; examine larger support. See INTEGER_DOMINANCE.md.

## #708 manuscript and constructive Bruhat audit — 2026-11-28 UTC

Previous full CI passed (19 Rust, 3 scalar Lean). Added constructive replay for 50,267 comparable four-pair multisets with all 16 subsets, exact integer matching bound, four scalar Lean helpers, LaTeX manuscript integer-two-prime-dominance.tex. Prior art index suggests overlap for fractional two-prime hinge; integer theorem novelty unverified. New CI pending. Next verify and investigate larger support/higher-dimensional counterexamples. No complete prize solution.

## #708 higher-dimensional barrier — 2026-11-28 UTC

Three-prime integer dominance disproved abstractly and on actual interval A={6,9,10,12,15}, I=[2305,2319], exact cover 6>n=5 (not >2n). Elementary proof and exhaustive independent subset check; 52,762 profiles visited, 23,056,093 frontier comparisons including failure. Two Rust regressions added. Manuscript indexed; check CI. Next investigate weaker triple cost or support-weighted pair overlap rather than attempting the false direct extension. No complete prize solution or novelty claim.

## #708 surrogate pair grouping — 2026-11-28 UTC

Three-page manuscript compiled in 46097477187; previous Bruhat Rust suite 21/21 passed. Proved stronger singleton/pair matching bound via exact initial-interval surrogate costs. Five-type all-triples example now certifies <=9 versus previous 24 and target 20, with explicit surrogate sets and JS DP. Two new Rust tests pending; check pending barrier/Lean CI. Next derive global estimates or barriers for surrogate matching bound and investigate additional structural routes. No full solution or novelty claim.

## #708 asymptotic surrogate barrier — 2026-11-28 UTC

Proved additive grouping with any bounded group size cannot certify universal 2n: A_n={3i+1:1<=i<=n}, M=3n+1, sum_p c_p/n diverges via c_p>=floor(n/p)-M/[p(p-1)] and Euler prime reciprocal divergence. Optimized capped pair bound eventually equals M. This is a method obstruction, not a conjecture counterexample. No new code or tests in this pass. Next bounded structural pass on common selected union/complement valuation surplus, then reassess #708; retain prior restricted theorem and manuscript. See SURROGATE_BARRIER.md.

## #708 shared-block repair — 2026-11-28 UTC

Proved uniform bound min(M,k+E_A(k)) from per-power positive discrepancy and prime-by-prime repair of a common block. For bounded disjoint unions of primitive progressions at M=O(n), gives n+o(n), including the additive grouping barrier family. Two Rust regressions added, pending CI. No full general bound or credible extension to arbitrary high discrepancy; next verify and consolidate notes, park #708 with concrete revisit triggers, proceed to next ranked candidate. No novelty or award claim.

## #708 closure and Shallit #4 screening — 2026-11-28 UTC

Final shared-block CI 46097871981 not fully verified; follow up before considering verification closed. Last fully completed run 46097688551 passed (25 Rust tests and 7 supporting Lean lemmas). Closure note and revisit triggers persisted. Shallit official £50 slide and sponsor partial-progress update checked; Nicol's indexed lower bound Omega(log L/(log log L)^2) recorded, full text unavailable directly. #708 remains active for verification only; next confirm final CI, park and activate Shallit #4 (dossier ready). No complete prize solution or award.

## Shallit #4 diagnostic verifier — 2026-11-28 UTC

Dependency-free Rust exact_size/minimum, complete DFA and partial epsilon-free NFA with initial zero; accepting witness and explicit table budget, independent accepting-set oracle (1,240 cases), reversal and directional controls. New CI pending. No research bound claimed. Next verify and audit construction.

## Shallit #4 replacement compression — 2026-11-28 UTC

Initial 5 Rust tests passed 46098211757. New informal auxiliary theorem: O(N log³N) universal replacement word for Nicol Lemma 9 via at most one ineligible string per endpoint fiber and conditional averaging. N! factor can be lcm(1..N); common suffix bottleneck remains. Two regressions added (65,536 fiber maps, greedy N=2 all 1,024 triples). Next verify CI and recover Lemma 10, seek simultaneous rank suffix compression. No improved full prize bound or novelty claim.

## Shallit #4 rank suffix audit — 2026-11-28 UTC

Seven Rust tests passed in 46098318522. Recovered exact Lemmas 10–11 (indexed mirror). Cubic per-table rank compression via unordered pair graph, polynomial replacement alphabet (all single-block variants), new Rust minimum-rank routine and subset-BFS oracle over 729 generator pairs. CI pending. Universal suffix still exp(O(N log N)), no improvement to prize lower bound. Next seek simultaneous suffix mechanism or concrete limitation; no novelty/award claim.

## Shallit #4 universal suffix barrier — 2026-11-28 UTC

Prefix-pattern absorbing detector family forces every universal min-rank word to contain all length-(N-1) binary patterns. Full Nicol legal-block alphabet inherits exponential lower bound (not restricted R', not a barrier to exp(O(N))). Two regressions added: 15,330 substring cases and delimiter controls. Next verify CI, investigate avoiding universal minimum rank or short merge-pair description, consolidate manuscript/Lean and reassess. No full H improvement or novelty claim.

## Shallit #4 refinement and manuscript — 2026-11-28 UTC

Refined auxiliary replacement to O(N log² N) using constant >=1/8 fraction of good delimiter choices per table/pair and prefix. Indexed Nicol Lemma 11 reviewed: minimum rank required for permutation powers; no general bypass established. Consolidated manuscript, three scalar Lean lemmas and one deterministic Rust regression. CI pending. Next verify and reassess; park unless concrete simultaneous rank compression or alternate construction. No prize improvement/novelty claim.

## Shallit closure and #552 screening — 2026-11-28 UTC

Rust 11/11 passed in 46098671315; Lean and manuscript verification not yet fully confirmed (46098671315, 46098671280). No credible remaining direct asymptotic improvement; closure and revisit conditions preserved. #552 pinned theorem inspected; exact equivalence with unbounded sqrt(m)-f(m), where f=max min degree of C4-free graphs, derived; historical $100 prize applies to asymptotic question only. Shallit active for final verification only; next confirm remaining CI and activate #552. No full prize solution, novelty or award.

## #552 general codegree constraints — 2026-11-28 UTC

For C4-free simple A, A²=J+diag(d-1)-B (missing codegree graph). Constant min-degree deficit implies degree spread O(1), B max degree O(sqrt(m)), all nonleading eigenvalues O(m^1/4), and O(sqrt(m)/epsilon²) exceptions to squared eigenvalue concentration at delta-1 via rank-one interlacing. Known polarity stability hypotheses too narrow (indexed source audit). Two tests added: exhaustive 1,024 graphs on five vertices and polarity controls. Next verify CI and investigate B algebra or alternate construction. No global Ramsey result or novelty claim.

## #552 cyclic sum graph route — 2026-11-28 UTC

Four Rust tests passed 46099084393. Derived strict modular Sidon necessity for loopless sum graph when |2G|>2|S|; standard converse known. Uniform bounded modular Sidon deficit across cyclic orders would refute #552 within this construction family. Quotient residue autocorrelation bounds proved, 8190 small subset controls pending CI. No global degree obstruction or prize solution. Next investigate arbitrary-order modular Sidon constructions and arithmetic constraints, avoid unbounded finite search. Novelty unverified.

## #552 modular parity — 2026-11-28 UTC

Five Rust tests passed in 46099181556. Eberhard–Manners projective-plane characterization remains conjectural. For even m, order-two character and missing involution give parity square obstruction: at m=k(k-1)+2 with k=4j²+1, no strict modular Sidon set of size k. Infinite one-unit obstruction only; no unbounded deficit. Two new Rust regressions pending. Next investigate non-sum graph construction or regularization, then consolidate and reassess. No prize or novelty claim.

## #552 polarity extension and consolidation — 2026-11-28 UTC

Seven Rust tests passed 46099300926. Intact polarity core allows <=2 old neighbors per new vertex (missing codegree graph bipartite), forcing t>= (delta-2)(delta-3)+1. Allowing e original edge deletions, e>=t L(L-2)/(8q) for L=delta-sqrt(t)-1>=2, from same-part neighbor pair packing. New two Rust tests (including 65,536 Fano edit/addition controls), three supporting scalar Lean lemmas and consolidated LaTeX manuscript. Pending CI. Next verify and reassess; park absent credible new global route. No full prize result, novelty or award.

## #552 closure and #241 screening — 2026-11-28 UTC

Rust 9/9 passed in 46099446156; remaining Lean and manuscript CI (46099446156, 46099446347) not yet fully confirmed. Closure/revisit triggers saved. #241 dossier pinned exact repeated-multiset B3 target and screened Rechnitzer 2026 autoconvolution (upper approx 1.51546117), November ill-distribution theorem. #552 active for final verification only; next confirm remaining CI and activate #241. No prize solution or novelty claim.

## #241 residue energy — 2026-11-28 UTC

Initial CI 46099742338 failed at incorrect ordered triple count k²(k-1); fixed k(k-1)², unordered count and multiplicity bound unchanged. Derived exact product-group smoothing and conditional 2/c³ >= M + half sum of nontrivial residue-character fourth powers; true energy ceiling equality forces fixed-modulus equidistribution. New exhaustive residue diagnostics pending. Next verify and investigate pointwise potential/independent constraints. No unconditional improvement, novelty or prize claim.

## #241 pointwise relaxation — 2026-11-28 UTC

CI 46099840472 passed 3/3. Explicit 64-bin rational density (W=10858) has signed triple peak <0.581; independent BigInt checked 400 quadratic endpoints/vertices. Thus M<=P<0.581 and this route alone cannot give coefficient below ~1.50991. Compactness and strict convexity yield P=M iff unique measure-energy minimizer satisfies global cap. No claim of actual B3 realization, improved upper constant or novelty. Rust replication queued. Next seek independent discrete packing constraints or construction.

## #241 local block packing — 2026-11-28 UTC

CI 46099956938 passed 4/4. Local signed triples with positive x in block i and y,z in any same block give k_i+k_i T-k_i²(k_i-1)/2<=3H-2. Mean occupancy >=1+eta implies K³<=6(1+eta)b²H/eta; hierarchical B3 outer index sets b->infinity then K/(MH)^(1/3)->0. Not universal upper improvement. Two new Rust regressions pending. Next fixed outer count or alternative construction, then consolidate/reassess. Novelty and full formalization pending.

## #241 translated lifts — 2026-11-28 UTC

CI 46100075087 passed 6/6. Same modular template translated into disjoint width-H blocks: pairwise underlying label overlap <=2 by B2 integer difference pigeonhole; K<=q+b(b-1), K²<=q(K+2b(b-1)). H=q³-1 gives no fixed-b normalized gain at reserved width, and vanishing coefficient for b->infinity, b=o(q^3/4). Does not exclude different algebraic templates, encodings or shorter actual diameter. Two regressions pending. Next alternative algebraic screen and consolidation. No novelty or prize claim.

## #241 affine directions and manuscript — 2026-11-28 UTC

Eight Rust tests passed 46100207823. Different normalized affine directions in cubic finite extension have disjoint ratio sets, so tagged modular B2 works. However two full q fibers in inner group q³-1 violate local tagged modular B3 packing. Does not exclude partial fibers or integer carries. Added prime-order finite field controls, three supporting scalar Lean lemmas and consolidated manuscript. CI pending. Next verify, reassess and park absent credible global route. No unrestricted improvement, novelty or prize solution.
