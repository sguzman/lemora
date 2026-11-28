# Local signed-triple packing and a hierarchical construction obstruction

2026-11-28 UTC. Self-contained discrete consequence of the usual B3 signed-triple injectivity; no novelty claim. This rules out a restricted construction strategy, not arbitrary dense B3 sets.

Let A subset [1,MH] be B3 in the multiset sense, and partition into M consecutive blocks of H integers. For occupied block i, numbered from zero, set A_i=A intersect [iH+1,(i+1)H], k_i=|A_i|. Let b be the number of occupied blocks, K=|A|, and T=sum_j k_j(k_j-1).

## Local packing lemma

Fix an occupied block i. Consider signed triples x+y-z with x in A_i and y,z in A_j, y!=z, x!=z. For j!=i, the positive elements are in different blocks, so their order is fixed by the requirement x in A_i. There are k_i k_j(k_j-1) such triples. For j=i, restrict x<=y to avoid swapping positives: k_i choices of z and binom(k_i,2) unordered pairs with repetition of elements of A_i excluding z, giving k_i²(k_i-1)/2. The signed triple injectivity lemma in SIGNED_PACKING.md guarantees all values are distinct across this union, including distinct j: the negative element and positive multiset determine j, and then x up to the imposed canonical ordering. They also avoid A by B2.

All values lie in the interval [iH+2-H,iH+2H-1], which has 3H-2 integers. Inserting the k_i elements of A_i gives the necessary condition

k_i + k_i T - k_i²(k_i-1)/2 <= 3H-2.     (1)

This is stronger than just applying a B3 bound within each block: it accounts for cancellations from every occupied block, no hypothesis on the outer index set needed. Taking i of maximum size, using T>=K²/b-K and the fact that the subtracted term is at most k_i T/2 gives

3H >= K/(2b) * (K²/b-K).

If K/b >= 1+eta for fixed eta>0, then T >= eta/(1+eta) * K²/b, whence

K³ <= [6(1+eta)/eta] b² H.              (2)

In particular for a sequence of dense B3 sets with K >= c(MH)^(1/3), c>0, and average occupancy >=1+eta, we obtain b >= sqrt(eta*c³/[6(1+eta)]) sqrt(M). This is a necessary coarse-scale occupancy lower bound under the stated non-singleton assumption.

## Restricted hierarchical obstruction

Suppose a digit-concatenation construction takes outer indices from a B3 set in [0,M-1], with b occupied outer indices and inner sets of offsets within a block of width H. The usual cubic count gives b³=O(M) (translate outer indices by one if desired). If b->infinity and K/b>=1+eta, then (2) gives

K³/(MH) <= [6(1+eta)/eta] b²/M = O_eta(1/b) -> 0.

Thus this natural hierarchical B3-on-B3 construction cannot even achieve a positive asymptotic normalized coefficient when the number of occupied outer blocks tends to infinity and mean inner occupancy stays bounded away from one. Arbitrary different inner sets are permitted; no identical-template assumption. A construction with essentially singleton blocks, bounded b, or a non-B3 outer index set is not ruled out. This is an obstruction to one method of disproving #241 by product lifting; it is not an improved upper bound for f(N).

For uniform block sizes k, (1) becomes k+k²(k-1)(b-1/2)<=3H-2, giving a direct finite search filter. Unlike ordinary Cartesian products (which immediately fail because of swapping coordinates), this bound holds even if inner offset sets differ and no immediate swaps occur.

## Verification and next steps

Previous rational peak certificate Rust CI 46099956938 passed all four tests. Added exact block-packing filter with checked u128 arithmetic and exhaustive small-case validation using every B3 subset of [1,12], widths 1..12, checking actual signed-center injection, range, and count; plus explicit filter regression cases. Pending CI. Independent mathematical novelty unverified; no full literature claim. Next examine fixed-number outer blocks and finite-template lifting using finite fields, or alternative discrete constraints that might beat the known upper constant. If no credible asymptotic route emerges, consolidate auxiliary results and park.

CI 46100075087 passed all six tests. Follow-up TRANSLATED_LIFTS.md addresses a fixed number of translated Bose–Chowla fibers, not requiring B3 outer indices.
