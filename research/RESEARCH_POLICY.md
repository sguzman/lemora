# Research depth, formalization and publication policy

Owner clarification, 2026-11-27: broad autonomy to write code, scripts, Lean,
LaTeX, use free CI and other research tools as needed within Lemora's prize
research scope. No dependency on local environment. Existing Nix-first,
no paid compute, no external submissions/contact without approval rules remain.

## Candidate screening versus sustained research

Three initial passes are a screening checkpoint, not a cap or proof of
exhaustion. Assess prior frontier, methods, obstacles, feasibility and award
direction. A credible new direction merits a sustained campaign with named
milestones, multiple approaches, experiments, theory and formal verification.
Do not rotate merely because a numerical pass limit was reached. Maintain a
bounded active work set, normally one main campaign, and revisit parked
problems if new ideas arise or at the end of the initial queue screening.
Parked means deferred with a documented obstacle and revisit trigger, not
disproved, exhausted or permanently abandoned. Prior #647 and #7 passes were
preliminary screening; their notes and code remain available. On resumption,
finish #128's initial assessment and periodically reassess research depth and
priority; do not blindly march through candidates.

## Milestones and evidence

Every substantial intermediate mathematical result can be valuable even if it
does not resolve the prize question. Maintain milestone entries with exact
statements, hypotheses, proof status, known literature, novelty assessment,
reproducible evidence, limitations and follow-up. Distinguish conjecture,
experimental evidence, informal proof, kernel-checked proof, independently
validated result and verified novelty. Reproductions and routine verifiers
are infrastructure, not automatically publishable mathematics.

- Formalize promising lemmas, reductions, special cases and full proofs in
  Lean under each problem dossier; retain exact statements and audit axioms.
  If formalization is blocked, record why and the outstanding obligations.
- Create a LaTeX manuscript or research note at a meaningful milestone,
  even when the original conjecture remains open. Use a per-problem
  paper/ directory, bibliographic references, explicit theorem/proof boundaries
  and reproducibility instructions. Clearly label draft, conditional and
  unverified claims. No fabricated citations or novelty claims.
- Compile manuscripts with a pinned Nix environment and CI when needed;
  store source and verify build evidence. Keep a compact milestone and
  manuscript index so the owner can review promising publication candidates.
- Review existing literature before recommending a result for publication.
  Flag possible independent overlap and cite it. Document AI assistance and
  authorship decisions; external release, prize claims and journal submission
  still require owner approval. Intermediate progress is not automatically
  prize-eligible.

Owner paused research on 2026-11-27. Persist this policy only; resume work
when the owner directs continuation.

## Breakthrough stop checkpoint — owner instruction 2026-11-27

When a complete prize problem or substantive previously unresolved mathematical
milestone is established, stop the auto-continue campaign for owner review.
Persist the exact theorem, proof, independent verification status, Lean and
LaTeX evidence, and novelty caveats. Report clearly whether it is a full prize
solution or a restricted theorem. End with [[MILESTONE]] followed by
[[INPUT_REQUIRED]] on its own final line; do not use [[CONTINUE]] for this
checkpoint. Resume only on the owner's explicit continuation. Routine tests,
known reproductions, unverified conjectures and intermediate engineering work
are not breakthrough stops. For a credible complete solution candidate,
stop and report even if full verification remains pending, with the precise
remaining obligations. Do not claim a prize or novelty prematurely.

## Stop checkpoint clarification — 2026-11-27

After the owner asked whether #128 or #64 was solved, the assistant clarified that automatic stops should be reserved for credible complete prize-problem solutions, not restricted intermediate theorems. Owner then explicitly continued. Continue reporting and persisting intermediate milestones without stopping; stop for a credible full prize solution or a required human decision. This supersedes the broader intermediate milestone stop rule.
