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
