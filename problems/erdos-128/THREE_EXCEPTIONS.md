# Three exceptional parts: light-side theorem

2026-11-27. Let seven Petersen parts have mass a>=0, and three
arbitrary exceptional parts have combined mass B<=3a. We prove
the sparse-half threshold for all choices of the three vertices,
all real weights and all integer blow-ups, including odd totals.

Finite support property: for each of the 120 three-element subsets
X of the Petersen vertices, there is a five-element subset S of
the complement that induces exactly two disjoint edges and one
isolated vertex. Independent JS enumeration of the explicit
disjointness graph verified all 120 cases. The Rust regression
independently enumerates all supports and verifies the matching
property; CI pending. The finite property has not yet been
kernel checked in Lean.

Let N=7a+B, k=N/2 (or floor(N/2) for integer weights), d=5a-k.
We have 0<=d<=2a: in the integer case k>=3a since N>=7a.
Take all five ordinary parts of S and remove a combined mass d
from one endpoint of each of the disjoint edges, at most a from
each endpoint. Their opposite endpoints remain full. The cost
is precisely 2a²-ad. Put delta=3a-B. Since 2d>=delta,

    N²-50(2a²-ad) >= delta²+5a delta >=0.

No restriction on the individual exceptional weights or adjacency
types is needed beyond their total. In particular this includes
zero ordinary weight (then B=0). The theorem is only for the
light-side region, not the whole three-exception family. Our
enumeration also found 60 of 360 ordered (X,i) choices lack the
four-ordinary-part isolated-heavy-vertex support used in the
two-exception proof. That proof cannot be naively extended.
For B>3a, seek separate supports using multiple exceptional parts,
or exact polyhedral/convex-hull certificates. No claim of novelty.

Next: formalize finite support enumeration in Lean and review
known weighted Petersen results before extending manuscripts.
