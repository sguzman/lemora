# Cyclic sum graphs: converse and quotient constraints

2026-11-28 UTC. Standard direction: a Sidon set S in a finite abelian group gives a C4-free Cayley sum graph, deleting loops, with minimum degree >=|S|-1. References: D. Daza, C. A. Trujillo and F. A. Benavides, Sidon sets and C4-saturated graphs, arXiv:1810.05262, https://arxiv.org/abs/1810.05262 (author list requires independent bibliographic audit; abstract confirms standard implication); Tait and Timmons, Orthogonal polarity graphs and Sidon sets, https://doi.org/10.1002/jgt.21890 (Bose–Chowla model is an induced polarity subgraph). The following converse in a size regime and quotient counting constraints are elementary; novelty not established.

Let G be a finite abelian group of order m and S subset G, k=|S|. The loopless graph has edges x!=y with x+y in S. For h!=0 write r(h)=#{(s,t) in S²:s-t=h}. In the graph WITH loops, common neighbors of x and x+h are the r(h) vertices y such that x+y and x+h+y are in S, independent of x. Removing loops can remove at most two of these common neighbors: x and x+h. If r(h)>=2 and the loopless graph is C4-free, for EVERY x at least one of these must be removed; hence 2x in S or 2x+2h in S. Consequently the image 2G of doubling lies in S union (S-2h), and |2G|<=2k.

Contraposition: if |2G|>2k, the loopless sum graph is C4-free iff every nonzero difference has multiplicity <=1 (strict Sidon property). The forward implication just proved and reverse by the common-neighbor count are exact. For cyclic G, |2G|=m/gcd(2,m), so m>4k suffices uniformly. For near-optimal C4-free cyclic sum graphs k=O(sqrt(m)) by min-degree counting, so all sufficiently large examples must come from genuine modular Sidon sets. Thus allowing repeated differences and relying solely on loop deletion cannot yield a new asymptotic construction in this family. This does not apply to arbitrary edge deletions or groups with very small doubling image.

If for every large m there exists a modular Sidon set of size >=sqrt(m)-C in Z/m, the resulting simple sum graphs have min degree >=sqrt(m)-(C+1), disproving the #552 prize conjecture by the exact equivalence in RESEARCH.md. Conversely a constant-deficit cyclic sum-graph construction at all orders would imply such modular Sidon sets. The equivalence is between this restricted construction route and uniform bounded modular Sidon deficit, not between all C4-free graphs and Sidon sets. Integer interval Sidon sets (#30) do not automatically transfer: unequal ordinary differences can coincide modulo m; choosing an interval of length <=m/2 avoids wrap at the cost of the leading constant.

## Quotient arithmetic filter

Let r divide m, let c_i count S in residue i modulo r. For each j mod r, the ordered difference count C_j=sum_i c_i c_(i-j) equals sum_{h congruent j mod r} r(h), with r(0)=k. Strict Sidon gives
C_0<=k+m/r-1; C_j<=m/r for j!=0.
Thus sum_i(c_i-k/r)^2 <= k-1+(m-k²)/r. The nonzero residue capacities also constrain autocorrelation, beyond balance alone. Necessary integer checks for search, not sufficient for Sidon. For r=2, k0,k1 counts satisfy 2k0k1<=m/2 and k0(k0-1)+k1(k1-1)<=m/2-1. For constant deficit k~sqrt(m), these inequalities by themselves do not show unbounded loss.

## Verification and next direction

Previous codegree CI 46099084393 passed 4/4 tests. New cyclic sum graph diagnostic checks all 8190 subsets of cyclic groups of orders 1..12, verifying strict Sidon sufficiency, converse in size regime and all divisor residue autocorrelations. Pending CI. No claims from small examples about asymptotics. Next investigate modular Sidon constructions across arbitrary orders, in particular whether quotient or difference packing constraints produce a provable restriction stronger than the elementary size bound. If not, preserve the bridge to queued Sidon candidates and examine non-sum graph constructions, rather than unbounded finite enumeration.

CI 46099181556 passed all five tests. Follow-up: MODULAR_PARITY.md proves an infinite one-unit size obstruction and documents the limits of the modular construction literature.
