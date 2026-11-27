# Erdős #128 — sparse halves in triangle-free graphs

Activated 2026-11-27. Advertised $250, difficulty 65/100. Actual award terms and eligibility unconfirmed. No external submission or prize contact.

- https://www.erdosproblems.com/128 (original page unavailable in this session)
- https://lefttosolve.com/p/Erdos128.erdos_128
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/128.lean
- https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0128
- https://github.com/cormundus/erdos-128-census (prior counterexample search, reports no counterexample)
- https://github.com/pma1999/erdos-128-sparse-halves (prior bound work)

Target: every finite triangle-free graph with n vertices admits a subset of floor(n/2) vertices inducing at most n²/50 edges. A counterexample has every such half strictly above the threshold. The default branch Lean statement uses 2*|S|+1 >= n and 50*edges>n²; confirm pinned statement and equivalence before claiming resolution. A larger subset cannot have fewer edges than its chosen floor-half subset, so the exact-half test suffices.

Prior work reports bounds above 1/50 and substantial searches; verify strongest available results, equality examples (balanced C5 blow-up), rounding, and counterexample frontier before selecting expensive search. Do not claim novelty for small graph enumeration.

Pass 1: independent exact verifier for triangle-freeness and minimum induced edge count over all floor-half subsets, with integer comparisons and known controls. Budget n<=20 for initial benchmark. Include complete bipartite, C5, balanced C5 blow-up, and triangle-containing negative controls; distinguish counterexample from equality. Then assess targeted weighted blow-ups, symmetry or structural approaches. No paid compute.
