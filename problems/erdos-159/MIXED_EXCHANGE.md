# Mixed-class exchange and an explicit averaging barrier

2026-11-28 UTC. Continuing EXCHANGE_MULTIPLICITY.md. G is finite simple C4-free, I maximum independent of size k, B outside I. Let A_v=N(v) intersect I, r_v=|A_v|>=1, and s_uv=|A_u intersect A_v|<=1 for distinct outside vertices. For fixed v, the A_u of its outside neighbors are pairwise disjoint, hence sum_{u~v,u in B} r_u<=k. At most r_v of these neighbors have s_uv=1.

## Mixed exchange inequality
For any chosen population H subset B, choose S subset I with independent probability p in (0,1]. Let W={v in H:A_v subset S}. Exchange implies alpha(G[W])<=|S|. Taking expectations of |W|-e(W)<=|S| gives
    sum_{v in H} p^r_v <= kp + sum_{uv in E(H)} p^(r_u+r_v-s_uv).
A stronger inequality follows from Caro-Wei: alpha(G[W])>=sum_{v in W} 1/(1+d_W(v)) (choose random ordering and keep vertices earlier than every neighbor). Conditional on v in W, E[d_W(v)]=sum_{u~v,u in H} p^(r_u-s_uv). Convexity of 1/(1+x) and total expectation yield
    sum_{v in H} p^r_v / (1+sum_{u~v,u in H}p^(r_u-s_uv)) <= kp.
No independence of the conditional neighbor inclusion events is needed. Also the exact pair budget is sum_v binom(r_v,2)<=binom(k,2).
These are necessary conditions, not sufficient, and no novelty claim.

## Explicit aggregate relaxation barrier
The following parameter family is not a graph construction. For integer r>=4 let
    k=r*2^r, m=2^(2r-2), d=2^(r-2).
Put all m outside vertices in multiplicity r, assign aggregate regular degree d with all adjacent intersections zero, and E=md/2. Then
    m=k^2/(4r^2), r=Theta(log k).
The pair budget m*r*(r-1)<=k*(k-1) holds; the local weighted degree budget dr<=k holds; E is integral and d<=m-1; the aggregate C4 pair-count condition m*d*(d-1)<=m*(m-1) for the outside graph holds. The edge-average inequality for H=B reduces to m*p^r<=kp+E*p^(2r). If p^r>=2/d, the edge term covers the left side. Otherwise p^(r-1)<=(2^(3-r))^((r-1)/r)<=2^(4-r), hence m*p^(r-1)<=2^(r+2)<=k.

Even the strengthened conditional-degree inequality for H=B is satisfied:
    m*p^r/(1+d*p^r)<=kp.
If p^r<=1/d then p^(r-1)<=2^(3-r) and m*p^(r-1)<=2^(r+1)<=k. Otherwise p>=1/2, and m/d=2^r<=k/2<=kp. Both arguments apply for all real p in (0,1]. They verify scalar relaxations for the whole population only, not realizability of any A_v, adjacency graph, or every subset H. In particular the family does not disprove the conjecture or all possible exchange methods.

Thus the pair budget, degree budget, whole-population edge-average inequality and its Jensen strengthening by themselves permit m of order k^2/log^2 k, with no fixed power improvement. A successful route needs structure beyond these aggregate constraints: nonuniform sampling, localized sets H, realizability of the incidence design or stronger exchange certificates. Fixed r results alone cannot settle the high-multiplicity regime.

## Verification
Prior CI 46091971008 completed both jobs; two supporting Lean lemmas passed (standard axioms only, no sorryAx), and Rust checked 33867 graphs including 8597 C4-free. Expanded Rust job 140815192016 in run 46092118171 passed all three tests. Its Lean job was still in progress when checked. Added independent exact half-sampling mixed-class expectation controls, plus integer checks of relaxed family budget and threshold certificates for r=4..30. These are finite regressions, not a formalization of the all-p theorem.
Next: investigate localized/nonuniform incidence constraints and the high-multiplicity regime; use known polarity/finite geometry controls before pursuing stronger asymptotic claims.
