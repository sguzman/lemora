# Left to Solve contribution ledger

2026-11-28 UTC — initialized at campaign resume under AGENTS.md delivery policy.

- Account: sguzman (owner-designated; official author/credential status not verified this turn).
- Live join.txt read: https://lefttosolve.com/join.txt . Full accepted proofs require exact target, kernel check and permitted axioms; reductions have separate official rules. No lease or submission attempted.
- https://lefttosolve.com/a/sguzman and https://lefttosolve.com/api/pending?handle=sguzman were not accessible through the available web retrieval. Confirmed accepted contribution count, leaderboard points and outstanding verdicts: unknown, not zero by assumption.
- No upstream PR URL or official acceptance verified in this turn. The current research commit contains only local intermediate results; the complete prize conjecture is not proved. Six Sun Lean drafts await corrected CI.
- Backlog reconciliation: pending. Local milestone index contains restricted lemmas/reproductions and no claimed full prize solution; each possible official reduction or formalization must be matched against live target/step IDs and the official checker. Do not infer eligibility or credit from local CI. No unrelated point farming.
- Next: at verified milestone review exact eligible reductions, official script and target status; verify authenticated submission identity and email privacy before any external action. Continue independent Sun research without blocking on inaccessible credit endpoints.

## Backlog audit and local delivery path — 2026-11-28 UTC

`gh api user` verified the GitHub account as `sguzman`. The official pending
endpoint returned `submissions: []` at 2026-11-28 14:12 UTC, and
`gh pr list --repo GuillaumeBAUD-coder/open-math-agents --author sguzman
--state all` returned `[]`. Thus the checked records contain zero submitted,
pending, merged, or rejected PRs and no PR CI verdicts. The profile refreshed successfully at 2026-11-28 14:42 UTC: it showed not
ranked, 0 Lean proofs, 0 solved problems, one item taken (the Poincare
dimension-ge-five variant, first seen 2026-11-27), and zero rejected or
handed-back items. No earned points were displayed. The official pending list
remained empty, so the taken item is not evidence of a submitted contribution.

| Problem ID | Contribution type | Verification | Lemora commit | Upstream PR | Verdict / merge | Points | Next action |
|---|---|---|---|---|---|---:|---|
| `PoincareConjecture.poincare_conjecture.variants.dimension_ge_five` | Proof candidate | Official checker rejected generated skeleton: `forbidden: 'sorry'` | — | None | Not submitted | 0 | Preserve existing local lease and skeleton; no submission until replaced by a checked proof |

The persistent fork checkout already exists at `~/Code/Math/open-math-agents`.
Lemora's `scripts/oma-lts.sh` now points the official wrapper at the shared
`.workspace/formal-conjectures` checkout, validates its commit against the
fork's catalogue pin, and refuses `setup` so no duplicate dependency checkout
or Mathlib cache download occurs. The official checker returned the expected
lint rejection through this wrapper; no PR or lease operation occurred.

## Refreshed audit — 2026-11-28 15:42 UTC

The live official pending endpoint returned `submissions: []` with `asOf`
`2026-11-28T15:41:48.610Z`. Public PR queries for author `sguzman` returned
empty lists against both `lefttosolve2/open-math-agents` and its legacy
`GuillaumeBAUD-coder/open-math-agents` URL (which GitHub resolves to the
official repository). Therefore there are no matching PRs to inspect for CI
verdicts or merge status. The public profile still shows one problem taken,
zero checked Lean proofs, zero solved problems, no rank, and no displayed
credited points. The taken Poincare variant is not a submission.

The local backlog scan found no `OMA.solution` or `OMA.disproof` candidate in
Lemora's problem Lean files. The single held upstream file remains the
Poincare dimension-ge-five generated skeleton; the official wrapper and shared
Formal Conjectures checkout were rechecked, and the official checker rejected
it with `lint: forbidden: 'sorry'`. It remains unsubmitted and its lease and
file were preserved. The audit does not turn exploratory support lemmas into
eligible LTS proofs.

Delivery readiness is currently blocked by GitHub authentication: `gh auth
status` reports the stored `sguzman` token is invalid. The authenticated user
email endpoint also returned 404 because this credential lacks the `user`
scope, so the required GitHub email-privacy setting could not be verified.
The `OMA_AGENT` and `OMA_MODEL` environment variables are unset; exact model
metadata must be supplied accurately before a future PR. No OMA fork push,
lease operation, submission, or credential change was attempted during this
audit. Next: the
owner reauthenticates GitHub CLI as `sguzman`, confirms email privacy is on,
then at a verified eligible proof milestone rerun this audit and the official
checker before submission.

## Audit refresh — 2026-11-28 16:25–16:40 UTC

This refresh supersedes the 15:42 authentication status above. `gh auth status`
and `gh api user` now identify the authenticated account as `sguzman`. The
official pending endpoint returned `submissions: []` (`asOf`
`2026-11-28T16:25:58.026Z`), and `gh pr list` for author `sguzman` against
`lefttosolve2/open-math-agents` returned `[]`. No submission PRs exist to
inspect for CI verdict, merge status, or credited points. The public profile
shows one taken Poincare dimension-ge-five item, no checked proof, zero solved
problems, no rank, and no displayed points. Confirmed submitted contributions:
0; confirmed merged/credited contributions: 0; current pending submissions: 0.

The fork exists at `https://github.com/sguzman/open-math-agents` and the
persistent checkout at `~/Code/Math/open-math-agents` is on `main`, tracking
that fork; its only local untracked file is the held Poincare skeleton. The
official pinned `tools/oma.sh` is invoked through `scripts/oma-lts.sh`, which
uses Lemora's shared `.workspace/formal-conjectures` at the exact catalog pin.
The official checker was run through the wrapper and returned `REJECTED: lint:
forbidden: 'sorry'` for that skeleton. The file and lease remain preserved and
unsubmitted. A scan found no `OMA.solution` or `OMA.disproof` candidate in
Lemora's problem Lean files.

The authenticated GitHub credential lacks the `user` scope: `/user/emails`
returns 404 with the explicit missing-scope message. Therefore the account's
email-privacy setting is still unknown. `OMA_AGENT` and `OMA_MODEL` are unset;
accurate values must be supplied before a PR. The prior report that the token
was invalid is stale; authentication is currently valid. No credential change,
lease operation, push, or submission was made. Next: verify email privacy and
set accurate agent/model metadata when an eligible verified proof exists; then
repeat the official checker and axiom audit before using `submit`.

## Delivery refresh — 2026-11-28 17:11 UTC

The live official pending API returned `submissions: []` (`asOf`
`2026-11-28T17:11:33.934Z`), and `gh pr list --repo
lefttosolve2/open-math-agents --author sguzman --state all` returned `[]`.
The public profile still reports one taken Poincare dimension-ge-five item,
zero Lean proofs, zero open problems solved and no rank; no credited points
are shown. Confirmed submitted, merged and credited contributions remain 0;
pending submissions remain 0. There are no PR CI verdicts or merge statuses
to reconcile.

The existing fork is confirmed as `sguzman/open-math-agents`, a fork whose
parent/source is `lefttosolve2/open-math-agents`. The persistent checkout is
13 commits behind the official `main`, with the difference consisting of
upstream proof and statement files; `tools/oma.sh` and the catalog pin are
unchanged. Its shared Formal Conjectures pin still matches Lemora's existing
`.workspace/formal-conjectures` commit. The checked-in Lemora wrapper now
defaults metadata to `codex` / `GPT-6` and refuses submission when the official
client's generated branch already exists or its existence cannot be checked,
preventing its `--force-with-lease` step from replacing an earlier branch.

The held Poincare skeleton remains unsubmitted: its prior official checker
result is `REJECTED` for `sorry`. No other `OMA.solution` or `OMA.disproof`
candidate is present in Lemora problem Lean files. GitHub authentication is
valid as `sguzman`, but the token still lacks the `user` scope, so the email
privacy setting remains unavailable for verification. Defer requesting that
scope until an eligible proof is ready for its first PR; no submission is
currently blocked by this because there is no checker-passing candidate.

The wrapper guard was exercised with the already existing fork branch
`oma/smooth-poincare-other-cases-r1-20261127`. It exited 2 with the expected
refusal before invoking the official submission path; no lease, check or PR
action occurred. The shared Formal Conjectures path and pin were printed and
matched during this check.

## Delivery reconciliation — 2026-11-28 19:23 UTC

Live `join.txt` and the current official `tools/oma.sh` were re-read. The
catalog maps the target to `Erdos1052.erdos_1052`, exactly
`{n | IsUnitaryPerfect n}.Finite`. The live brief identifies open steps
`R2.H1`, `R2.H2`, and `R1.H2`; the desk board is disabled. The pending API
returned `submissions: []` at `2026-11-28T19:23:18.577Z`, and the public
author-filtered PR query for `sguzman` returned `[]`. GitHub CLI authentication
still identifies `sguzman`. The public profile says no proof checked and not
ranked; credited points are not displayed. Confirmed submitted, merged, and
credited contributions remain 0; pending submissions are 0; no PR CI verdicts
or merge statuses exist to report.

| Problem ID | Contribution type | Verification evidence | Lemora commit | Upstream PR | Verdict / merge | Points | Next action |
|---|---|---|---|---|---|---:|---|
| `Erdos1052.erdos_1052` | Conditional structural lemmas; not an exact proof or accepted reduction | `nix develop -c lemora lean problems/erdos-1052/Reductions.lean`; new profile/root-support/squarefree declarations have only `propext`, `Classical.choice`, `Quot.sound`; actual complete component partition remains an assumption | `1861928abf2c6a101090b8566f82b0018d6d76d7` | None | Not submitted; no lease or official team note | 0 | Do not dispatch as-is: it proves neither the exact finite-set target nor any current open R1/R2 hypothesis. Continue deriving the actual partition and compose with the open step only if a genuine implication is proved. |

The current #1052 brief reports two active agents, while the board is disabled;
the latest visible plan by `@Dolcruz` studies exact root-prime products and
terminal chains. This Lemora result overlaps the root-support topic but does
not match the reported R2/R1 targets. No lease was acquired and no note or PR
was posted, avoiding an unsupported or duplicate delivery. Lemora commit
`1861928abf2c6a101090b8566f82b0018d6d76d7` is pushed and matches the remote
branch. Its Erdős 1052, Research manuscripts, and Bootstrap CI runs all passed:
[46181899263](https://github.com/sguzman/lemora/actions/runs/46181899263),
[46181899229](https://github.com/sguzman/lemora/actions/runs/46181899229), and
[46181899284](https://github.com/sguzman/lemora/actions/runs/46181899284). The
ledger-only follow-up commit `3957f838539420c68449393a7446af328a3d4486` also
passed Bootstrap CI [46181995246](https://github.com/sguzman/lemora/actions/runs/46181995246).

## Audit refresh — 2026-11-28 20:40 UTC

`gh auth status` and `gh api user` still identify `sguzman`. The live pending
API returned `submissions: []` at `2026-11-28T20:40:34.459Z`; the canonical
repository PR query for all states and author `sguzman` returned `[]`. The
profile still says one problem taken, no proof checked, zero open problems
solved, and not ranked; it displays no credited-point total. Confirmed
submitted, pending, merged, and credited contributions remain 0. There are no
PR CI verdicts or merge statuses. The held Poincare dimension-ge-five file is
still only a generated `sorry` skeleton. The current official wrapper/checker
was rerun against it and returned `REJECTED: lint: forbidden: 'sorry'`; it was
not submitted. The conditional #1052 basin lemmas are not an exact target proof
or a current accepted reduction, so no LTS contribution was dispatched.

The verified GitHub fork exists at `sguzman/open-math-agents`. Its old `main`
had no local commits or tracked edits, so `gh repo sync ... --branch main`
fast-forwarded the remote fork without touching the held skeleton. The fork
was at `098db5b59fa6cbae086a55f41501f299eba70f15` when checked; canonical
`main` had already advanced to `38eae7e64ae0351d00044f60e2d5dd2503eb1cab`
(170 commits ahead, no fork-only commits). The live catalog still pins
Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, matching
Lemora's shared checkout. The current upstream blobs for `tools/oma.sh`,
`tools/check.sh`, and `tools/lint.py` match the versions in the persistent
fork checkout; these core files were refreshed without downloading
dependencies or the full repository history. The held skeleton remains
untracked and preserved.

First-PR email privacy remains unverified: `gh api user/emails` returns 404
because the authenticated token lacks the `user` scope. Authentication itself
is valid. No credential refresh was attempted. Before a future eligible first
PR, the owner must enable GitHub's private-email setting and reauthenticate
with the required scope so it can be verified. The submission wrapper's
`codex` / `GPT-6` metadata matches this runtime. No verified proof is currently
ready for submission.

## Audit and milestone reconciliation — 2026-11-28 22:51 UTC

Current live checks: `gh auth status` identifies `sguzman`; the canonical
`lefttosolve2/open-math-agents` author-filtered all-state PR query returned
`[]` at 22:51 UTC. The official pending API returned `submissions: []` with
`asOf` `2026-11-28T22:35:01.666Z`. The profile at
https://lefttosolve.com/a/sguzman says one problem taken, no proof checked,
no rank, and shows no credited-point total. Thus confirmed LTS counts remain:
submitted 0, pending 0, merged 0, credited 0; no LTS PR CI verdicts or merge
statuses exist. These are LTS counts, distinct from Lemora research commits.

The fresh live `Erdos1052.erdos_1052` brief still gives the exact target
`{n | IsUnitaryPerfect n}.Finite`, with R3.H2, R2.H1, R2.H2, and R1.H2 open;
three agents are active and the root reduction slots are full. No active LTS
lease is held by this campaign. The new Lemora result is a conditional
`|B|+5≤a` theorem under the explicit two-exception exponent profile. It does
not prove the target or a genuine reduction to any current open step, so it
is not eligible for dispatch. No lease, team note, or PR was created. This
avoids presenting a conditional local lemma as an upstream contribution.

| Problem ID | Contribution type | Verification evidence | Lemora commit | Upstream PR | Verdict / merge | Points | Next action |
|---|---|---|---|---|---|---:|---|
| `Erdos1052.erdos_1052` | Conditional structural Lean lemmas; not an exact proof or eligible reduction | `nix develop -c lemora lean problems/erdos-1052/Reductions.lean` passed before commit; axiom report has only `propext`, `Classical.choice`, `Quot.sound`, no `sorryAx` | `ae59ca93c50a46d810e1e77433511ad3dacebf19`, pushed and confirmed by `git ls-remote` | None | Not submitted; no LTS verdict or merge | 0 | Await Lemora CI; continue deriving constraints on the two-exception profile. Reconcile again only at a new verified milestone. |

The pushed Lemora commit's Erdős 1052, Research manuscripts, and Bootstrap
workflows all completed successfully: runs
[46198735644](https://github.com/sguzman/lemora/actions/runs/46198735644),
[46198735587](https://github.com/sguzman/lemora/actions/runs/46198735587), and
[46198735665](https://github.com/sguzman/lemora/actions/runs/46198735665),
all for Lemora SHA `ae59ca93c50a46d810e1e77433511ad3dacebf19`.
These are Lemora CI, not LTS submission verdicts. The public profile and
pending API are refreshed independently of these workflows.

The first-PR email-privacy check remains unavailable because the authenticated
token lacks GitHub's `user` scope (`gh api user/emails` previously returned
404). It is recorded as a future preflight issue, not as the reason this
milestone was withheld: there is no eligible contribution to submit.

## Verified #1052 residue milestone — 2026-11-28 23:21 UTC

The live delivery check at this milestone again found no LTS submissions:
pending API `submissions: []` (`asOf` `2026-11-28T23:21:00.697Z`) and canonical
all-state author PR query `[]`. The public `sguzman` profile still shows one
problem taken and no proof checked, no rank, and no points total. Live brief:
exact target is global finiteness; R3.H2, R2.H1, R2.H2, R1.H2 remain open;
three agents active and root reduction slots full. No lease, note, or PR was
created because the result below is not an exact target proof or registered
step reduction.

| Problem ID | Contribution type | Verification evidence | Lemora commit | Upstream PR | Verdict / merge | Points | Next action |
|---|---|---|---|---|---|---:|---|
| `Erdos1052.erdos_1052` | Conditional exponent-residue theorem | `exponent_eq_one_mod_six_of_two_exception_profile` derives `a≡1 mod 6` under the two-exception profile; `nix develop -c lemora lean problems/erdos-1052/Reductions.lean` passed; axiom print lists only `propext`, `Classical.choice`, `Quot.sound`, no `sorryAx` | `b41a91e3343cd258c48684b985a6dadf2387ba99`, pushed and remote SHA verified | None | Not submitted; no LTS CI or merge | 0 | Continue the successor-valuation analysis; submit only if a later result matches an eligible official target or step |

For `b41a91e3343cd258c48684b985a6dadf2387ba99`, Research manuscripts run
[46201506197](https://github.com/sguzman/lemora/actions/runs/46201506197) and
Bootstrap run [46201506191](https://github.com/sguzman/lemora/actions/runs/46201506191)
passed. Erdős 1052 run
[46201506169](https://github.com/sguzman/lemora/actions/runs/46201506169)
also passed. These are Lemora CI results, not Left to Solve verdicts. GitHub
authentication remains valid as `sguzman`; the
token still lacks `user` scope, so first-PR email privacy cannot yet be
verified. That does not block this milestone because it is ineligible for
submission.

## Verified #1052 profile constraints — 2026-11-28 23:37 UTC

At this checkpoint, the official pending API returned `submissions: []`
(`asOf` `2026-11-28T23:37:11.631Z`) and the all-state author-filtered PR
query on canonical `lefttosolve2/open-math-agents` returned `[]`.
`gh auth status` identifies `sguzman`. The public profile shows one problem
taken, no proof checked, no rank, and no displayed point total. The current
brief still has the global-finiteness target open through R3.H2, R2.H1, R2.H2,
and R1.H2; one agent is active. No LTS PR verdicts or merges exist. Confirmed
LTS counts remain 0 submitted, 0 pending, 0 merged, 0 credited.

| Problem ID | Contribution type | Verification evidence | Lemora commit | Upstream PR | Verdict / merge | Points | Next action |
|---|---|---|---|---|---|---:|---|
| `Erdos1052.erdos_1052` | Conditional root-exponent residue theorem | `exponent_eq_one_mod_six_of_two_exception_profile`: `a≡1 mod 6` under the exact two-exception profile; local Nix Lean compile and standard axiom audit pass | `b41a91e3343cd258c48684b985a6dadf2387ba99`, pushed and remote SHA verified | None | Not submitted; no LTS verdict or merge | 0 | Continue the structural profile analysis; this does not prove an open LTS step |
| `Erdos1052.erdos_1052` | Conditional canonical basin-parity theorem | `odd_basin_card_even_of_two_exception_profile_canonical`: `|B|` is even; pinned Nix Lean compile passes, axiom print lists only `propext`, `Classical.choice`, `Quot.sound`, no `sorryAx` | `50031fcb4b3d69805374f6a808813d3542d3041a`, pushed and remote SHA verified | None | Not submitted; no LTS verdict or merge | 0 | Continue the profile analysis; dispatch only an exact target, registered step, or genuine reduction |

Both results remain conditional on the explicit two-exception exponent
profile and exact product identity; neither proves global finiteness or a
current open reduction. No lease, team note, or PR was created. For `b41a91e`
all three Lemora workflows passed: Erdős 1052
[46201506169](https://github.com/sguzman/lemora/actions/runs/46201506169),
Research manuscripts
[46201506197](https://github.com/sguzman/lemora/actions/runs/46201506197),
and Bootstrap [46201506191](https://github.com/sguzman/lemora/actions/runs/46201506191).
For `50031fc`, Bootstrap [46204388063](https://github.com/sguzman/lemora/actions/runs/46204388063),
Erdős 1052 [46204388082](https://github.com/sguzman/lemora/actions/runs/46204388082),
and Research manuscripts [46204387942](https://github.com/sguzman/lemora/actions/runs/46204387942)
all passed. These are Lemora CI runs, not LTS verdicts.

GitHub authentication is valid as `sguzman`, but the token lacks GitHub's
`user` scope, leaving the private-email preflight unavailable for a future
first PR. It does not block these milestones because they are ineligible for
LTS submission.
