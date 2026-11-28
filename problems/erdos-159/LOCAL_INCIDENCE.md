# Local incidence and nonuniform exchange

2026-11-28 UTC. Continue MIXED_EXCHANGE.md; no full solution or novelty claim.

For maximum independent I, let B be the complement and A_v=N(v) intersect I. For i in I write B_i={v in B:i in A_v}. Distinct B_i,B_j intersect in at most one vertex. For each v in B, |N_B(v) intersect B_i|<=1 by the common-neighbor condition on v,i. Consequently G[B_i] is a matching plus isolated vertices, the edges between B_i minus B_j and B_j minus B_i form a matching, and
  sum_{v in B_i} d_B(v) <= |B|.
This counts ordered incidences from B_i to B, including both directions of internal edges. More generally, for nonnegative weights w(v) on B, sum_{u in B} w(u)|N_B(u) intersect B_i|<=sum_{u in B}w(u). These are local constraints lost in the aggregate family. They do not directly force a power saving.

Nonuniform exchange: choose each i in I independently with probability p_i in (0,1]. Put P_v=product_{i in A_v} p_i. For any H subset B, surviving vertex v requires A_v subset S; joint edge survival is product over A_u union A_v. The exchange argument and conditional Caro-Wei/Jensen give
  sum_{v in H} P_v <= sum_i p_i + sum_{uv in E(H)} product_{i in A_u union A_v}p_i,
  sum_{v in H} P_v/(1+sum_{u in N(v) intersect H} product_{i in A_u minus A_v}p_i) <= sum_i p_i.
No conditional independence among neighbors is needed. These hold for every H and probability vector. Choosing p_i close to zero outside a local set recovers localized exchange. No optimization yielding a polynomial saving for all incidence systems is known here. The previous aggregate relaxation counterfamily is not claimed feasible for these new constraints.

## Geometry controls
Construct orthogonal polarity graphs ER_q for prime q=2,3,5: projective points represented uniquely by (1,a,b), (0,1,b), (0,0,1); distinct points adjacent iff their dot product is zero mod q. This yields q^2+q+1 vertices. For distinct points their orthogonal planes meet in a one-dimensional subspace, so at most one common neighbor; loops are removed. Vertex degree q or q+1. This is an established construction, not a new Ramsey lower bound.

Compute exact alpha with include/exclude recursion, choosing a maximum residual-degree pivot, upper bounding by residual vertex count minus size of any disjoint-edge matching; each independent set omits at least one vertex per such edge. Explicit 2,000,000-node cap per graph; if exceeded, test fails rather than reporting an uncertified optimum. Verify witness, C4-freeness, per-incidence matching and local degree sums. For small graph controls test nonuniform exchange with p_i in {1/4,3/4}, using integer subset weights with denominator 4^k. These controls are not asymptotic evidence. Prior mixed Rust job 140815576433 passed (job conclusion checked); exact log count and Lean rerun pending. Initial Lean verified two supporting lemmas, no sorryAx.

Next: inspect new results; investigate whether local geometry constrains maximum independent sets in a way stronger than known polarity graph results, or pivot to construction/disproof route. Do not treat small q as evidence of an exponent.
