# Polynomial universal replacement word

2026-11-28 UTC. Source: John Nicol, Further Remarks on Separating Words, arXiv:2608.30928v1, section 5, Lemmas 8,9,11–13, indexed text recovered from https://arxiv-org.hckseu1-xqad.com/html/2608.30928v1. Lemma 10 still not fully inspected. This improves the length of the auxiliary construction in Lemma 9, not the overall separation lower bound. Novelty and independent review unverified.

## Statement

Use Nicol's alphabets Gamma={1,2,#}, Sigma=Gamma union {@}; G_k=( {1,2}* 1 {1,2}^{k-1} # )^+. For N>=2 take k=ceil(log_2(2N²)), hence 2^k>=2N². There exists z in G_k of length O(N(log N)^3) such that for every complete N-state Sigma transition table D and every ordered pair of states p,q there is h outside G_k of equal length acting on p,q as z does. Nicol's stated Lemma 9 gives N^{O(N)} by concatenating one replacement block per triple. We keep the same conclusion and k=O(log N).

## Proof

Let prefix Z be any concatenation of good blocks. For a fixed triple (D,p,q), define f(s)=(delta(p,Zs),delta(q,Zs)) on {1,2}^k. It has at most N² fibers. Call s eligible if some t in its fiber has a coordinate ell with s_ell=1 and t_ell=2. There is at most one ineligible s per fiber: an ineligible s has its set of 1-coordinates contained in every set of 1-coordinates in the fiber, and two such sets must equal. Thus at least 2^k-N² strings s are eligible, and there are at least this many distinct good (s,ell) pairs.

Choose a block by choosing ell uniformly in {1,...,k}, then choosing s uniformly among strings with s_ell=1. Append x=s 2^{ell-1} #. All k*2^{k-1} choices are equally likely and x belongs to G_k. If a witness t exists at the chosen ell, replace x by y=t 2^{ell-1} #; y has kth letter before # equal to 2, and reading Zx or Zy has equal effect on both states of the fixed triple. Probability of success is at least (2^k-N²)/(k*2^{k-1})>=1/k, uniformly over the actual prefix Z. Once a triple has succeeded, its replacement remains valid after every common suffix. Because each block ends in #, replacing exactly one good block by a bad one makes the full replacement h lie outside G_k.

There are m=N^{4N+2} triples. The expected number remaining uncovered after T blocks is at most m(1-1/k)^T<=m exp(-T/k). With T=ceil(k(log m+1)), this is <1, so some sequence covers every triple. Equivalently, choose each block maximizing the number of as-yet-uncovered triples it serves; averaging guarantees at least a 1/k fraction of the remaining triples regardless of the prefix. This gives a deterministic existence argument, not a polynomial-time algorithm: naive evaluation still enumerates all tables. Each block has at most 2k symbols, so |z|<=2k ceil(k(log m+1))=O(N(log N)^3).

## Consequences and limitations

Nicol's subsequent common-suffix/minimum-rank construction (Lemma 10) and power repetition (Lemma 11) still introduce other length costs. Replace N! by lcm(1,...,N) in Lemma 11 without changing the argument because every permutation cycle has length <=N. This reduces that factor to exp(O(N)), but the minimum-rank suffix remains the major unreviewed bottleneck. The two improvements do not yet establish a better asymptotic H(L) lower bound. To improve the overall exponent from N log N to O(N), need a common suffix with length exp(O(N)) or another way to simultaneously force the relevant maps to act as permutations. Next recover Lemma 10 and determine whether its rank-reduction stages admit shared compression. Do not claim a full prize result from this auxiliary theorem.

## Verification

Initial Rust verifier CI 46098211757 passed all five tests, including 1,240 independent oracle comparisons. Added tests exhaustively checking the fiber eligibility count for all maps from 3-bit strings to four labels (4^8 maps), and construct a greedy universal replacement word for N=2 across all 256 four-letter tables and 1,024 ordered triples, validating every replacement by direct transition replay. CI pending. The proof is informal; finite checks are not general formalization.

Follow-up: COMMON_RANK_SUFFIX.md audits Lemma 10 and reduces each individual rank word to O(N³) blocks and the replacement alphabet to polynomial size. Universal suffix length still exp(O(N log N)).

## Constant-fraction refinement (2026-11-28 UTC)

Write k=16 ceil(log_2 N), and choose a uniform k-bit prefix s and a uniform coordinate ell conditional on the bit at ell being 1 (the good letter in Nicol's notation). Equivalently choose uniformly among the k*2^(k-1) good pairs (s,ell). For a fixed table and starting pair after any current prefix, partition the cube into at most N² endpoint fibers. A good pair fails precisely if its coordinate is forced to 1 throughout its fiber.

Call a fiber small if its size is <2^(3k/4); the total number of strings in small fibers is <=N² 2^(3k/4)<=2^(7k/8)<=2^k/4 since k>=16. In every other fiber at most k/4 coordinates are forced to 1: if f coordinates are fixed to 1, there are at most 2^(k-f) strings in that fiber. For a uniformly chosen string the mean number of forced 1 coordinates is therefore <=(k/4)*(1-alpha)+k*alpha <=7k/16, where alpha is the small-fiber mass <=1/4. There are exactly k*2^(k-1) good pairs overall. Consequently the number of failing pairs is <=(7k/16)*2^k, so at least 1/8 of good pairs succeed. This holds for every endpoint map, including all prefixes of the greedy construction.

With m=N^(4N+2) triples, the same conditional averaging argument now requires only T=ceil(8(log m+1)) blocks; uncovered count <=m(7/8)^T<1. Each block length <=2k, hence the universal replacement word has length O(N log² N), improving our earlier O(N log³ N) bound. The restricted alphabet of single-block variants is still polynomial (2^k<=2^16 N^16); its larger exponent is irrelevant for the auxiliary existence result but may hurt algorithms using it. No change to Nicol's overall lower bound: common suffix remains exp(O(N log N)). The elementary finite counting proof does not rely on Shannon entropy.

CI adds a deterministic binary-cube diagnostic k=16, testing endpoint maps with <=4 fibers, including maps with forced coordinates and deliberately small fibers. This is only a test of the counting lemma, not proof of the full asymptotic theorem. 
