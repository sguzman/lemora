# Polarity extension and edge-edit obstruction

2026-11-28 UTC. Elementary consequence of the looped polarity identity and two-path packing. No novelty claim. The result applies to extensions of an identified polarity core, not arbitrary C4-free graphs.

Let P be the simple graph of a polarity of a projective plane of order q, on v=q²+q+1 vertices, and U the set of absolute points (looped vertices before taking the simple graph). Its looped symmetric incidence matrix satisfies A²=qI+J. In particular distinct absolute points cannot be adjacent: otherwise each would be a common neighbor in the looped graph, giving two. For distinct x,y, the unique looped common neighbor is lost when removing loops only if it equals x or y, in which case x,y are adjacent and one is absolute. Conversely such an edge loses its unique common neighbor. Thus the missing-codegree graph of P is exactly the edges between U and its complement, a bipartite graph.

If H is C4-free and contains P as a subgraph on its original vertices, the P-neighborhood of any new vertex must be a clique in the missing-codegree graph of P: any pair with an old common neighbor would give a C4. Since that graph is bipartite, every new vertex has at most two old neighbors. With t>=1 new vertices, their induced graph has minimum degree at least delta(H)-2, so if delta(H)>=3 then t >= (delta(H)-2)(delta(H)-3)+1 by pair counting. Hence no sequence q->infinity, t=o(q²), t>=1, can preserve the polarity core and attain minimum degree sqrt(v+t)-O(1). This covers adding edges as well as vertices, provided the original edges remain.

## Quantitative edge-edit version

Now allow deletion of e original edges, with arbitrary added edges (including within the old core). Let c_z be the number of old neighbors of new vertex z, and cbar their average. Any pair of its old neighbors in the same part of the partition U / V(P)\U originally had exactly one simple common neighbor. This original length-two path must have been destroyed by a deletion; additions cannot destroy it. Moreover the same unordered pair cannot occur in the neighborhood of two different new vertices, since that itself forms a C4.

Each removed original edge destroys at most 2q original length-two paths, since the simple degrees of its endpoints are <=q+1. If a_z and b_z are counts of old neighbors in the two parts, then
sum_z [binom(a_z,2)+binom(b_z,2)] <= 2q e.
The summand is >= c_z(c_z-2)/4 by a_z²+b_z²>=c_z²/2. By Cauchy-Schwarz,
8q e >= t cbar(cbar-2).
The C4-free induced graph on the t new vertices has average degree <= (1+sqrt(4t-3))/2 <= sqrt(t)+1 by Jensen and pair counting, so cbar >= delta(H)-sqrt(t)-1. Put L=delta(H)-sqrt(t)-1. If L>=2, monotonicity gives e >= t L(L-2)/(8q).

In particular when t=o(q²), t>=1 and delta(H)>=sqrt(v+t)-C for fixed C, we have L>=q-o(q), so e >= (1-o(1))tq/8. This is a necessary edit budget, not a sufficient construction. For t much larger than q, the required edit count is much larger than q², but still can be o(q³). It does not exclude such edits, large new sets, or graphs without a polarity core; it does not settle #552. This result complements the induced-deletion bound rather than proving a stability theorem.

## Verification

Previous CI 46099300926 passed seven Rust tests. Added two regressions: all nonempty candidate neighbor sets for intact prime-order cores q=2,3,5 (q=5 uses subsets of size <=3 only), and all edge-deleted q=2 cores with every new-neighbor subset, checking pair budgets and C4 validity. Tests pending. Next compile consolidated manuscript and supporting Lean arithmetic, then reassess.