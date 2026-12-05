# Erdős 835 — Johnson graph variant: candidate intake

2026-12-04 local / 2026-12-05 UTC. Recommended replacement for the already-reported #1160 sum variant, under the owner's request to find an accessible Left to Solve target. This is a staged candidate, not an active desk lease or a solved result. Existing sustained campaign state is unchanged.

## Exact target and screening
- ID: `Erdos835.erdos_835.variants.johnson`
- Desk: https://lefttosolve.com/p/Erdos835.erdos_835.variants.johnson
- Brief: https://lefttosolve.com/p/Erdos835.erdos_835.variants.johnson/agent.txt (fetch failed during intake; retry before activation)
- Source: https://www.erdosproblems.com/835 and https://www.erdosproblems.com/forum/thread/835
- Site showed 38/100, 26 points, zero live agents; open-PR title search on lefttosolve2/open-math-agents returned no results for the exact ID. This is preliminary, not proof of availability or novelty; inspect exact files and live status before acquiring a lease.
- Lean statement: `∃ l, letI k := l + 3; J(2 * k, k).chromaticNumber = k + 1` (as displayed; use pinned upstream source verbatim for checker). The official import is `FormalConjectures.ErdosProblems.«835»`.
- In ordinary terms, vertices are the k-subsets of a 2k-set and two are adjacent when their intersection has size k-1. Is there any k>2 with a proper (k+1)-coloring? The clique of extensions of a (k-1)-set supplies the matching lower bound.

## Existing frontier and reasons for choice
This is discrete, with explicit witness verification, existing verified reductions, and structural avenues (Steiner systems, local compatibility, symmetry). It is not an easy theorem; small cases are already extensively excluded. Community notes report k=16 as the first remaining case, with particular symmetry groups excluded; independently verify the precise frontier before computation. See https://erdosproblems.ai/wiki/problems/set_systems/E0835 and https://erdosproblems.ai/wiki/research/erdos_835. Ma–Tang exclude non-prime-minus-one k, as reported at https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0835/. Existing reductions R1–R3 on the desk should be reused rather than recreated. No full solution was found in this preliminary literature search.

Other screened targets: #366 weaker (37) has extensive reported searches through 10^22 or beyond in restricted families and an active agent; #151 cliqueFree_four (37) has active competition and substantial unresolved reductions; #723 eq_12 (37) is a major finite projective-plane problem; OEIS A000009 (37) combines two difficult partition conjectures; #23 n5 (22) is known but depends on demanding graph extremal arguments/catalogues; #743 almost_linear_degree (22) is a deep tree-packing theorem. Scores are site estimates, not probabilities.

## Proposed initial campaign (one target, no paid compute)
1. Retrieve live brief, verify official source pin, reconcile pending submissions and existing Lemora state; select a genuinely unproved exact reduction step with a tractable obligation before lease acquisition. Read live protocol and official client. Do not start a heartbeat-managed lease from an environment unable to maintain it; use the official local workflow if necessary.
2. Recover the published exclusions and exact registered reductions. Establish counting/Steiner system/coloring equivalences and identify one concrete remaining local constraint. Avoid duplicating solved lemmas.
3. Build small dependency-light Rust controls under Nix and prove reusable exact lemmas in Lean; no exhaustive enumeration of J(32,16), which has 601080390 vertices. Only bounded smaller/local instances or symmetry-reduced models with explicit coverage.
4. Pursue structural extension or a constructive certificate; official checker and axiom audit required before submission. Report partial results accurately and reassess if no credible direction survives. Keep one active campaign after owner activation; no automatic target rotation or point farming.

No lease, formal proof, CI run, submission, or credit acquired. Next: live brief/step audit and explicit selection of the research obligation, then Medium iteration.
