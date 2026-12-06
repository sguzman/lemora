# MSE-698138 — twin-prime factor criterion

2026-12-05 UTC. Owner directed switch from A000166 after external delivery blockers. A000166 H2 remains parked and its verified H1 shorter candidate remains in the fork branch; no more submission retries unless explicitly requested. Preserve other sustained campaigns.

## Exact target and status

Left to Solve https://lefttosolve.com/p/mse-698138 (28 points, known result, zero live agents at observed page). Exact upstream source https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mse-698138.lean, blob aa3da10c55947f1db4f3901f7d7c37b702fb2686, fetched directly. Source Math Stack Exchange https://math.stackexchange.com/questions/698138. The original page and agent brief were inaccessible through web; no literature novelty claim. Exact title search for open PRs returned no matches (best effort); exact merged proof read returned 429, so absence is unverified. No lease or external action. This is screening and internal research, not a registered assignment. Known-result label is independently supported by the elementary argument below.

```lean
def excluded (k : ℤ) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
    (k = 6*a*b+a+b ∨ k = 6*a*b-a-b ∨ k = 6*a*b+a-b ∨ k = 6*a*b-a+b)
theorem main : ∀ (k : ℤ), 0 < k →
    ((Prime (6*k-1) ∧ Prime (6*k+1)) ↔ ¬ excluded k)
```

## Complete elementary argument (informal, not Lean verified)

For k > 0, both z=6k±1 are >1. For any such z, non-primality is equivalent to existence of a factorization z=xy with integers x,y>1 (apply elementary factorization to the positive natural number z). Since z is coprime to 6, so are x,y; therefore x,y are congruent to 1 or -1 modulo 6. Each can be written 6a+u with a>0 and u∈{1,-1}, because x>1 excludes the only positive representative with a=0. Similarly y=6b+v. Thus z=6(6ab+av+bu)+uv. Since z=6k+s with s=±1 and uv=±1, comparison modulo 6 forces s=uv, and then k=6ab+av+bu. This is one of the four excluded forms. Conversely, if k is one of the four forms, choose the corresponding u,v∈{±1}; then 6k+uv=(6a+u)(6b+v), with both factors ≥5, so at least one twin candidate is composite. Taking complements yields precisely the official biconditional. No claim about infinitely many twin primes.

## Formalization plan
1. Prove positive integer composite iff two positive nontrivial factors via Nat.prime_iff_prime_int and Nat.not_prime_iff_exists_dvd_lt.
2. Prove factor residues by finite 6×6 residue classification or coprimality.
3. Use integer division to express factors as 6a±1 with positive a; use ring for the product identity, omega for congruence and linear cancellation.
4. Prove exact statement as OMA.solution with official imports, no sorry or new axioms; check current upstream statement/prerequisites, existing proof and competing PRs before preparing a submission; use existing official CI for kernel validation, no new infrastructure. Because delivery is blocked, keep all work inside Lemora unless an authorized working PR route is available. Stop rather than continue if target already solved, and do not repeatedly retry a blocked API.

Rejected screening alternatives: A153330.conjecture3 has prior solved-elsewhere reports and difficult finite-record dependencies; A1146 has unresolved mixed even-number case; A120424.conjecture1 has unproved asymptotic drift estimates; A079402 has a recent submitted proof and substantial RSK/hook-length dependencies; A276788, A276798, A381015 are already checked. No other campaign activated.

## Verified result — 2026-12-06

Official candidate-kernel run https://github.com/sguzman/lemora/actions/runs/47591368685 completed successfully, job 145898284953, evidence artifact 15964430411. Exact candidate commit a3af21d7f7970c7e15287f38273d02b2e3509b70, upstream pin 59d40954bce334e5dab6607ac79ec70648461fb2, SHA256 47add1606f6f2d43d49e387bbbb06d837e1b5b68eba6717b6ebf7e188bb9caa1. Workflow requires accepted verdict and exact allowed-axiom reason. Previous run reported only a primality conversion error, repaired using Int.prime_iff_natAbs_prime.mpr. No lease, submission, merge or credit claimed. Live eligibility and authorized dispatch remain separate from verified mathematical completion. Prior cross-fork creation permission failure remains a known delivery constraint.

## Dispatch review — 2026-12-06 13:45 UTC
Live page reports 28 points, zero agents; proof path 404, statement unchanged, title search empty. However live agent brief lists historical competing PRs. Direct metadata confirms #157583, #157865 and #92649 still open against main with exact title; #87318 closed unmerged. File-list calls all failed internally, so exact changed paths cannot be verified; search result was a false negative for these titles. Pending rejection endpoint inaccessible via web. Do not dispatch or claim a lease while competition screen remains inconclusive. Preserve accepted candidate. No new external writes or credit claimed. Next: audit exact competing paths if accessible, otherwise park dispatch and screen a different target.

## Competition confirmed — 2026-12-06 13:46 UTC
Direct reads of exact proof path at PR head commits succeeded for #157583 (Solfanbtc, 660b63a8f051b5b2b4a263ae6d3098cc220a7e7d) and #157865 (yhay81, 79b48bb72f41d7a117fdaf4d13a441665167ea58). Both contain competing formal proofs of the same statement, and their authors report local checker acceptance (not independently verified here). #92649 body also describes the same argument; head file read returned 429. Park external dispatch to avoid duplication. Our independent official kernel acceptance stands; no external credit claimed. No more competition retries needed. Next campaign selection should check agent brief and direct PR metadata before investing in a proof, not rely on GitHub title search alone.
