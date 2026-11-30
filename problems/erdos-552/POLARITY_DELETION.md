# Induced polarity graph deletion barrier

2026-11-28 UTC. Prior art: Tait and Timmons, Small dense subgraphs of polarity graphs and the extremal number for the 4-cycle, Lemma 2.1 (indexed text https://mathweb.ucsd.edu/~mtait/polaritysubgraphs.pdf); standard looped polarity matrix identity. Zhang–Chen–Cheng, Polarity graphs and Ramsey numbers for C4 versus stars (https://research.polyu.edu.hk/en/publications/polarity-graphs-and-ramsey-numbers-for-csub4subversus-stars/) gives exact values near odd prime-power squares. Catalog https://www.erdosproblems.com/latex/552 attributes current lower-bound loss to prime gaps. Full primary paper proofs not yet audited. The following is an elementary spectral consequence, novelty unverified.

Let v=q²+q+1, A the symmetric incidence matrix of a polarity of a projective plane of order q, including a 1 on the diagonal for absolute points. Row sums are q+1. Two distinct polar lines intersect in exactly one point, so A²=qI+J. For a subset S of m points (1<=m<=v), put alpha=m/v and x=1_S-alpha*1. Then x perpendicular to 1, ||x||²=m(1-alpha), and ||Ax||²=q||x||². By Cauchy-Schwarz,

1_S^T A 1_S <= (q+1)m²/v + sqrt(q)m(1-alpha).

The simple induced graph removes the diagonal loops, so its minimum degree delta is at most the average looped row count in S. Thus delta <= (q+1)alpha + sqrt(q)(1-alpha).

If alpha>=1/2 and q>=64, write t=v-m. Since sqrt(v)>=q, 

sqrt(m)-delta >= q(sqrt(alpha)-alpha)-alpha-sqrt(q)(1-alpha)
= (1-alpha)[q sqrt(alpha)/(1+sqrt(alpha))-sqrt(q)]-alpha
>= q t/(4v)-1.

The last inequality uses sqrt(alpha)>=2/3, hence ratio>=2/5, and sqrt(q)<=q/8, yielding 2/5-1/8>=1/4. In particular if q->infinity and t/q->infinity while m>=v/2, then sqrt(m)-delta->infinity. Constant-deficit induced polarity subgraphs retaining at least half their vertices must delete O(q) points (t<=4v(C+1)/q if deficit<=C). The argument is uniform across all polarities, not just the coordinate model.

This does NOT show f(m), the best min degree across ALL C4-free graphs, has unbounded deficit. It rules out filling large gaps between plane orders simply by deleting many vertices from a nearby larger polarity graph. It also leaves smaller induced subsets, arbitrary graphs, and constructions involving modifications/other geometries outside its scope. Even a gap between prime powers alone does not exclude non-Desarguesian planes or near-polarity graphs. No claimed new global Ramsey bound.

Implementation: dependency-free prime-order coordinate graph (projective points [1,a,b], [0,1,a], [0,0,1]; dot product zero mod prime). Verifies exact A² identity at q=2,3,5,7,11, and all 8,318 nonempty induced subsets for q=2,3 against the squared integer spectral inequality |v*B-(q+1)m²|²<=q*m²(v-m)² (B includes loops). Tests pending. Only prime orders implemented, no claim of enumerating arbitrary C4-free graphs. Next investigate local codegree deficiency and whether any stability result genuinely forces near-polarity structure at min degree sqrt(m)-O(1), rather than assuming it.
