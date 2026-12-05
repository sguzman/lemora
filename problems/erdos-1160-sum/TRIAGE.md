# Erdős 1160 — sum: intake triage (2026-12-04)

**Disposition: do not activate or claim as open research.** Owner selected this exact target; literature screening found an existing proof report and an external formalization. No new campaign, lease, PR, or proof credit was acquired. Existing Lemora campaigns remain unchanged.

- Exact ID: `Erdos1160.erdos_1160.variants.sum`
- Desk: https://lefttosolve.com/p/Erdos1160.erdos_1160.variants.sum (displayed open, difficulty 37/100, 24 points, zero active agents when consulted)
- Live brief: https://lefttosolve.com/p/Erdos1160.erdos_1160.variants.sum/agent.txt
- Exact Lean target: `∀ᶠ m : ℕ in atTop, ∑ n ∈ Finset.Ico 1 (2 ^ m), g n ≤ g (2 ^ m)`; `g` counts finite group isomorphism classes. Upstream formal-conjectures pin in brief: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## Literature match
Yinan Li and Youming Qiao, *From almost tight p-group enumeration to 2-group domination among finite groups*, https://arxiv.org/html/2610.14509v3, Corollary 1.5 / 15.11, states that F(2^m−1)/f(2^m) tends to zero and gives the strict inequality eventually. Their f counts groups up to isomorphism and F is the cumulative count, so this is stronger than the exact target. The preprint proof was located; no independent line-by-line mathematical review was performed. The claim does not establish the specific threshold m≥7.

## Formalization match
https://github.com/siddsrini/erdos-1160-sum-lean at reported commit `f333f523d493cc61393019abc6c068bf61324d08` claims the identical target with a clean axiom audit on 2026-12-02. Its README and the live brief report that the proof requires additional CFSG/TauCeti dependencies outside the current single-file checker. We did not independently compile it. Another brief note reports the desk returned HTTP 409 `reported_solved_elsewhere` on 2026-12-02. Do not force a lease or duplicate the prior report.

## Next action
Await owner selection of another genuinely open exact target; perform literature/PR/desk screening before activation. If owner explicitly chooses verification or a distinct stronger question instead, scope that separately, credit the prior work, and do not represent it as a new solution of this target.
