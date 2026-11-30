# Two-palette parity-block lifts: a density obstruction

2026-11-28 UTC. Candidate informal restricted theorem. Originality unconfirmed; no resolution of general Erdős 86.

Partition the n coordinates into k blocks of positive sizes d_i, sum d_i=n. Each block has two fixed nonempty edge sets H_i^+, H_i^- in Q_{d_i}, each square-free. For each block i and parity vector of the other blocks, select one of these two palettes; all edges inside block i in that fiber are selected according to this palette. The choice cannot depend on the detailed vertices in other blocks, only their parities. Label the macro edge of Q_k in direction i by + or - according to that choice (its endpoints have the same other-block parities). Within each block order palettes so that density a_i>=b_i. The palette sets need not be disjoint initially.

## Mixed squares
Fix a macro square in directions i,j. The two parallel macro edges in direction i correspond to two block-i palettes P,P', and similarly Q,Q' in direction j. A fully selected mixed square exists above it if and only if P intersect P' and Q intersect Q' are both nonempty. Indeed choose one edge from each intersection. Each block edge has one endpoint of each parity, so the product of the two edges, with arbitrary vertices of the prescribed parities in all remaining blocks, gives the mixed square; conversely any such square uses those intersections.

Consequently if a lift is square-free, at least one pair of parallel labels differs on every macro square: equal labels select identical nonempty palettes. Macro sign patterns with both opposite pairs equal are precisely 0,4, or 2-opposite plus edges. All these are forbidden; odd and 2-adjacent are allowed by this necessary condition. If all palette pairs are disjoint, the condition is also sufficient (within-block squares already excluded).

Also at most one block has intersecting palettes: if two did, every possible macro square between them would have nonempty intersections on both axes. Denote that exceptional block size d_0, or d_0=0 if none.

## Weighted bound on the remaining blocks
First suppose all palette pairs disjoint. Then a_i+b_i<=1. Use weights w_i=d_i(a_i-b_i)>=0. Write s_i(z) for the label sign of the macro edge at vertex z in direction i and h(z)=sum_i w_i s_i(z). Expanding the square and summing over z, each pair of directions contributes 2 w_i w_j times the cyclic adjacent-sign product sum over its macro squares. As in SQUARE_DEFECTS.md, the only allowed types (odd, adjacent-two) have zero contribution. Therefore
    mean_z h(z)^2 = sum_i w_i^2.
The overall lifted edge density is
    rho = (sum_i d_i(a_i+b_i) + mean_z h(z))/(2n).
Each block's share of total cube edges is d_i/n; the parity vector of other blocks is uniform, so the displayed average is exact. Cauchy-Schwarz yields
    rho <= 1/2 + sqrt(sum_i d_i^2)/(2n).
If one block has intersecting palettes, bound its density trivially by 1. Fix its macro parity, apply the same field bound on the other blocks, and average the two bounds. This gives
    rho <= 1/2 + (d_0 + sqrt(sum_{i != 0} d_i^2))/(2n).
For k=1 the trivial bound suffices. In both cases if max_i d_i=o(n), then d_0/n=o(1) and sum d_i^2<=n max d_i=o(n^2), so limsup rho<=1/2. For equal-size disjoint blocks this is 1/2+1/(2sqrt(k)). This excludes a class of product lifts, not arbitrary lifts. In particular empty palettes, >2 palettes, dependence on detailed block coordinates, and a macroscopic block are outside the theorem.

## Controls
Existing Rust verifier 46093288617 job 140818904092 passed six tests (log checked); preceding Lean reruns pending when inspected. New exact control enumerates every macro mask in Q3 (4096), lifts each to Q6 with three blocks of size two, disjoint nonempty palettes of sizes 3 and 1. It compares direct micro face counts with the exact macro mixed-square criterion and checks density/weighted bound for every valid lift. A second exhaustive Q2 macro control uses intersecting palettes on both blocks to confirm no valid lift. Finite checks are not a formal proof of the theorem. Next examine empty or multi-palette variants and whether there is a credible scalable construction outside the restriction. No external submission.
