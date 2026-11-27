# Quotient peeling and local forbidden-cycle pruning

2026-11-27. Follow-up to COMPONENT_QUOTIENT.md.

Exact polynomial criterion. Delete any one low-degree component.
Whenever a high vertex has one or two surviving low neighbors,
delete all remaining components containing those neighbors.
Ignore high vertices with zero surviving neighbors. Repeat to a
fixed point. Every qualifying min-degree-three subgraph avoiding
the seed must avoid every component deleted in this process:
inductively a high vertex with residual degree at most two cannot
belong to that subgraph, so neither can any of its low neighbors
or their components. Conversely the surviving components together
with their high neighbors form a min-degree-three subgraph if
nonempty. This is the unique largest possible core avoiding the
seed. Therefore the original graph is critical iff peeling from
every seed leaves nothing. At most c rounds per seed, each scanning
the weighted incidence matrix, so O(c^2 * |H| * c) elementary
operations for the simple implementation. This is the usual
3-core deletion principle specialized to the quotient; no claim
of new core algorithm or better global degree bound.

C4 pruning: for a high vertex h and a low component C, the sets
N(v) intersect C for v in N(h) intersect C are pairwise disjoint.
Otherwise a shared neighbor w gives the 4-cycle h-v-w-v'-h
with all four vertices distinct. Thus
 sum_{v in N(h) intersect C} deg_C(v) <= |C|.
The known low-induced minimum degree >=1 implies w(h,C)<=|C|,
but the weighted form is stronger when some such vertices have
two or three internal neighbors. A trigger for complement deletion
requires w(h,C)>=deg(h)-2, giving a local capacity check.
Also two neighbors of h cannot be endpoints of a simple path
of length six inside C (would close C8). Two internally disjoint
length-four paths between the same distinct high vertices are
likewise forbidden. These are local pruning constraints, not
global improvements over Ducoffe--Dumitru. No credible argument
to lift them into a stronger general density bound was found.

Rust compares peeling with exhaustive quotient and direct
subgraph tests; additional synthetic matrix tests and a C4-free
min-degree-three graph made by subdividing K5 edges and matching
disjoint original edges. That graph is a C4-free control, not
a counterexample or a C8-free claim. CI pending. Previous run
46081512519 passed 24 Rust tests and 15 Lean supporting lemmas.

Campaign assessment: restricted gadget exclusions, exact ring
arithmetic and local quotient constraints are preserved; the
actual admissible block remains missing and no global improvement
over existing structural literature has been established.
After the final CI, park this campaign with revisit triggers
and begin #470(i). No claim of full resolution or novelty.
