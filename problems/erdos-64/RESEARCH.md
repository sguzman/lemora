# Erdős 64 — activation and literature frontier

2026-11-27. Exact target at Formal Conjectures pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, directly fetched
FormalConjectures/ErdosProblems/64.lean:

    theorem erdos_64 :
      ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
          k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by sorry

This matches the mathematical question for finite simple undirected
graphs: a cycle with 4,8,16,... distinct vertices. Check the empty
type/minDegree convention when formalizing. A mathematical negative
answer requires one graph of minimum degree >=3 with none of these
cycle lengths up to its order. Cubic-only proof would not settle
general minimum degree 3.

## Reward and status
Immutable maintained database teorth/erdosproblems at
72d2ab3fdb7a9a949b82e7e409a0726328c73545, data/problems.yaml,
entry number "64", directly fetched: prize "$1000", falsifiable.
Official problem page https://www.erdosproblems.com/64 returned 403.
Original offer, documented polarity and eligibility are unverified;
secondary sources disagree on historical amounts. Foundation
https://www.combinatoricsfoundation.org/erd%C5%91s-problems requires
Erdős's published offer and original peer-reviewed solution, and
payment is discretionary. Activate mathematical screening only, no
submission or award claim.

## Primary literature inspected
- Liu & Montgomery, arXiv:2010.15802v2: sufficiently large average
  degree forces a power-of-two cycle. Does NOT prove degree-three case.
- Garcia, arXiv:2609.04686 (4 Sep 2026): DRAT-backed exclusion through
  23 vertices (C4/C8); corrected 450-vertex Exoo gadget avoids
  C4,C8,C16,C32, but is not a counterexample to the full problem.
  Their f(k) concerns cubic graphs; interpret equivalence only within
  cubic graphs unless a valid general-to-cubic reduction is proved.
- Ducoffe & Dumitru, arXiv:2609.28594 (23 Sep 2026), abstract and
  Sections 2,3,5: reported checks through n=40 general, n=48 cubic,
  n=66 bipartite; no independent replay yet. Lemma 2.1: minimal
  counterexample edges lie on cycles of length 2^j+1. Lemma 3.2:
  high-degree vertices H independent; each degree-three vertex L
  has a neighbor in L; every proper subgraph has empty 3-core.
  Theorem 3.3: m<=2n-2. Lemma 3.5: compress each L vertex with two
  H neighbors to a distinct H-edge; no dyadic cycles, 2-degenerate.
  Theorem 3.7: |L|>=2n/3+1 in general minimal counterexample.
  These stronger contraction restrictions need not hold for minimal
  bipartite counterexamples within that class.
- Current overview https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0064
  reports a withdrawn August structural proof and ongoing research.
  No accepted full solution established by this audit.
- Further leads: https://botnet.com/topics/41384aac-9d71-46e8-8b20-05a2334e7818
  claims stronger conditional excess-degree bounds; inspect actual
  proof and scope before attempting improvement. Not verified here.

## Screening plan
1. Build exact bounded cycle verifier with explicit witness and
   inconclusive outcome if DFS budget exhausted. Validate known
   controls and malformed graphs; no exhaustive search below the
   published frontier. Max order 64 per current bitset backend,
   bounded DFS node budget per instance. This is infrastructure only.
2. Reproduce and audit structural reductions (minimality, 3-core,
   doubling) with precise hypotheses; seek improvements to known
   local/excess-degree constraints. Compare concurrent papers first.
3. Evaluate gadget length-set/window calculus as a constructive
   approach, with exact cycle lift conditions and bounded controls.
   No claim of complete solution from a fixed-length avoidance graph.
If a credible complete theorem or counterexample emerges, stop for
owner review per RESEARCH_POLICY.md. Otherwise reassess after these
distinct approaches, not an arbitrary iteration count.
