# Arbitrary palette lifts and empty-palette extension

2026-11-28 UTC. Informal restricted theorem; originality unconfirmed. This does not settle #86.

Retain the parity-dependent block architecture of BLOCK_LIFTS.md, but allow an arbitrary finite family of square-free internal edge sets in each block, including empty sets. For block i of size d_i let U_i be the union of all palettes actually used, u_i its density in Q_{d_i}. Write n=sum d_i, k=number of blocks and w_i=d_i*u_i. If U_i is empty use weight zero.

## Exact random restriction
Independently select one edge e_i uniformly from U_i for each nonempty block. On the macro cube Q_k select a direction-i edge precisely when its assigned palette contains e_i (select none in an empty block). Every resulting macro graph is C4-free: a selected macro square would exhibit an edge in the intersection of its two direction-i palettes and an edge in the intersection of its two direction-j palettes, lifting to a selected micro square. Conversely, any selected mixed micro square is witnessed by a choice of the sampled internal edges (choices in unrelated nonempty blocks arbitrary). Thus the mixed-square condition is equivalent to square-freeness of every such sample. Within-block square-freeness is an additional requirement.

Let r_i denote the selected fraction of direction-i macro edges in the sample. The exact original density is
    rho = E_sample[sum_i w_i*r_i]/n.
Indeed conditional on a macro edge's palette P, its sampling probability is |P|/|U_i|, and its contribution to micro density is d_i/n times |P|/|E(Q_{d_i})| averaged over parallel macro edges.

## Weighted cube bound
Sort nonnegative w_1>=...>=w_k, put w_{k+1}=0. For any C4-free macro graph, by restriction to every fiber of the first j directions,
    sum_{i<=j} r_i <= j*D_j
where D_j=ex(Q_j,C4)/|E(Q_j)|. Summation by parts gives
    sum_i w_i*r_i <= sum_{j=1}^k (w_j-w_{j+1})*j*D_j.
By the elementary rooted-star bound from LOCAL_STATISTICS.md, D_j <= (2j+1)/(3j), including j=1. Hence
    rho <= (2*sum_i d_i*u_i + max_i d_i*u_i)/(3n).
In particular if all palette unions have density <=3/4, then rho <=1/2+max_i d_i/(4n). This is independent of the number of palettes, and needs no flag algebra. More generally if max d_i=o(n), and weighted mean union density has limsup <=3/4, then limsup rho<=1/2.

Using the reported Baber asymptotic bound D_infty<=0.60318, the same weighted inequality gives rho<= (0.60318+o(1))*sum_i d_i*u_i/n when max d_i=o(n), with additive o(1) interpretation if sum weights is small. Proof: fix epsilon>0 and J such that D_j<=0.60318+epsilon for j>=J; contribution of j<J in excess of that constant is bounded by J*max w_i/n, which vanishes. Thus weighted mean union density <=0.5/0.60318 asymptotically suffices. This threshold is about 0.829, not a new unconditional cube bound.

## Two palettes, now including empty sets
Assume d_i>=2 and max d_i=o(n). Partition blocks into those with two nonempty palettes A and those with at most one nonempty palette B. Fix macro parities of B when analyzing A; the earlier two-palette bound applies on this subcube (at most one intersecting pair in A), yielding contribution <= (sum_{i in A}d_i + d_0 + sqrt(sum_{i in A,i!=0}d_i^2))/(2n). For empty A take zero. Fix A parities when analyzing B. The union in every B block is one square-free palette or empty, of density <=3/4 by face incidence since d_i>=2. Apply weighted cube bound within B: contribution <= sum_{i in B}d_i/(2n)+max_{i in B}d_i/(4n) (zero if empty). Average over the fixed parities in each case. Combining gives rho<=1/2+o(1). Therefore allowing empty palettes does not salvage the two-palette architecture with all blocks of size at least two and no macroscopic block. Singleton blocks with empty palettes are not covered by that corollary: they can encode an unrestricted macro problem.

## Limits and next step
The arbitrary-palette reduction alone does not force density <=1/2 when unions are dense. It does not prove the macro conjecture or rule out vertex-dependent lifts. The remaining plausible lift regime requires dense unions and more than two palettes, or additional detailed dependencies. Investigate whether the palette intersection structure gives a stronger bound, then assess campaign disposition. Avoid blind finite-record searches.

## Verification
Previous two-palette verifier run 46093366163 job 140819159134 passed seven tests (logs inspected). New exact regression enumerates all 81 assignments of three palettes to the four Q2 macro edges, constructs micro Q4, checks every random edge sample from each block, independently compares mixed-square detection, checks density averaging and weighted bound. No new asymptotic unrestricted result.
