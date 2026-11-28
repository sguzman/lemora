# Erdős 159 — cycle-complete Ramsey power saving

2026-11-28 UTC. Exact target at pinned Formal Conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53, FormalConjectures/ErdosProblems/159.lean:
    exists c : R, 0 < c and exists C : R, for every natural n >= 1,
    graphRamsey (cycleGraph 4) (completeGraph (Fin n)) <= C*n^(2-c).
Original: Erdős, Problems and Results in Combinatorial Analysis and Combinatorial Number Theory (1978), pp.29–40, equation (5), p.34, https://combinatorica.hu/~p_erdos/1978-36.pdf. Extracted text explicitly gives $100 for proof or disproof of the strict eventual power-saving inequality. Screenshot retrieval timed out; original extracted text inspected. Strict eventual inequality and pinned all-n big-O statement equivalent by shrinking positive exponent and absorbing finite exceptions. Payment not guaranteed; no contact or submission.

## Frontier
- https://www.erdosproblems.com/159 indexed March 7 2026 revision lists open and classical bounds. Direct live Left to Solve page inaccessible. No lease.
- Verstraete, Recent progress in Ramsey Theory, https://arxiv.org/html/2503.22094v1, section 1.2 Conjecture 3 (2025) reports upper O(t^2/log^2 t), lower Omega(t^(3/2)/log t) via random C4-free process or polarity graph and transference. Lower bound improves the older Spencer logarithmic factor listed on the problem index. The result for K4 versus Kt is NOT for C4.
- Cambie–Freschi, A general bound on R(C_k,H), https://arxiv.org/abs/2606.11174 (June 2026), abstract states R(C_k,H) <= (k-1)e(H)+1 for H without isolates; plugging H=K_t is quadratic, not a power saving. Secondary indexed text identifies #159 as still open; full paper not inspected.
- No later complete resolution located in limited search. Do not claim exhaustive literature review.

## Equivalent research target
For every C4-free simple graph on N vertices, prove alpha(G) >= b*N^(1/2+delta) for absolute b,delta>0. Invert to get R(C4,K_t)=O(t^(1/(1/2+delta))) with exponent below two. Conversely invert the Ramsey bound; finite exceptions absorbed. C4 is forbidden as a subgraph, not merely induced. To disprove the conjecture need asymptotic constructions for arbitrarily small power losses, not any single finite witness.

## Structural starting point (elementary, not novelty)
Distinct vertices have at most one common neighbor. Thus sum_v binom(d(v),2)<=binom(N,2). Each neighborhood induces maximum degree <=1: if x in N(v) is adjacent to two other neighbors y,z, then v-y-x-z-v is a C4. Therefore alpha(G)>=ceil(Delta/2). Greedy deletion gives alpha>=N/(Delta+1). These only yield square-root scale. A power-saving proof may restrict attention to graphs with degrees near N^(1/2): if alpha < N^(1/2+delta), then Delta < 2N^(1/2+delta); repeatedly delete vertices of degree < N^(1/2-delta)/4. If at least N/2 deleted, their induced graph has a degeneracy ordering and an independent set >= (N/2)/(N^(1/2-delta)/4+1), exceeding the hypothesized alpha for large N. Hence a linear-sized core with minimum degree at least that threshold remains. The core inherits C4-freeness and alpha bound. This does not regularize degrees to constant ratio; polynomial slack remains. Not a new result.

## Screening plan
1. Verify elementary neighborhood/codegree and core reductions; inspect classical Szemeredi logarithmic proof and modern survey before attempting to improve. Falsifiable objective: identify exact bottleneck and distinguish restricted results. Rust small-graph controls exhaustive up to N=6 (at most 32768 masks for N=6), not a new Ramsey record; Lean scalar/supporting lemmas.
2. Investigate near-extremal codegree incidence geometry and independent sets spanning neighborhoods. Objective: find a genuinely stronger polynomial bound on a defined class, or explicit obstruction to the proposed lemma. Use polarity graphs or incidence graphs as positive/negative controls; bounded instances, no blind Ramsey search.
3. Consider disproof route via transference, C4-free process or design constructions; seek a new exponent improvement beyond 3/2, not merely finite graphs. If no credible route, record exact barrier and revisit triggers; do not rotate solely on number of passes.
No full proof, award or external submission. Next step: classical bound proof audit and exact verifier.
