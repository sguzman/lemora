# Common suffix audit and pair-compression bound

2026-11-28 UTC. Nicol, arXiv:2608.30928v1, §5.2 Lemma 10 and §5.3 Lemma 11 recovered in indexed text at https://arxiv-org.hckseu1-xqad.com/html/2608.30928v1. This resolves the previous source-access bottleneck for those lemmas. The individual minimum-rank bound below is elementary standard synchronization reasoning; no novelty claim.

Let z be the polynomial replacement word and R the finite alphabet of blocks @h, h outside G_k, |h|=|z|. For a fixed complete table D, regard each block as a total transformation on N states. Let r be the minimum rank (minimum size of an image of Q) over words in R*. Nicol uses a shortest min-rank word of fewer than 2^N blocks.

## Individual rank reduction

Consider any current image P of size s>r. A word realizing rank r on Q maps P to at most r states, so some distinct p,q in P are mergeable by a word in R*. The graph of unordered pairs has at most binom(N,2) non-diagonal vertices. A shortest path to a diagonal pair visits no non-diagonal vertex twice. Hence there is a merging word of at most binom(N,2) blocks. Applying it to P decreases its cardinality by at least one. Repeat until size r; total at most (N-r)binom(N,2) blocks. Conversely if no pair in P is mergeable, no word can reduce the image; P must have size r. This argument requires only complete transformations, including R's finite but huge alphabet.

Concatenate one such word e_D per table as in Nicol, preceded by the fixed legal block @1^|z|. The same minimum-rank argument shows every table D has reached rank r_D after the whole suffix w. Consequently |w| <= (1+N^{4N}(N-1)binom(N,2))(|z|+1), rather than the earlier (1+N^{4N}2^N)(|z|+1). Isomorphic tables could be deduplicated, but the general exponential-in-N-log-N count remains. With lcm(1,...,N) replacing N!, and z polynomial, the hard-pair length remains exp(O(N log N)). Thus the known lower bound H(L)=Omega(log L/(log log L)^2) is not improved by these changes. No claimed solution or prize eligibility.

## Small alphabet reduction for replacement witnesses

The proof in POLYNOMIAL_REPLACEMENT.md modifies just one block of z: keep all other blocks, replace its k-bit prefix with one of at most 2^k possible prefixes having the chosen delimiter-test coordinate 2. Thus all replacement witnesses may be taken from a common set of size <=T*2^{k-1}=O(N^3(log N)^2), independent of D,p,q. Let R' consist of the corresponding @h plus @1^|z|. Nicol's Lemma 11 proof works verbatim with R' instead of R, since it only uses the existence of one replacement for each pair. This is a polynomial generator alphabet, not a polynomial universal rank suffix. The cubic single-table compression bound holds also for R'. Concatenating individual min-rank words is still exp(O(N log N)); naively sampling words of length O(N^2) over R' gives a worse bound. No unjustified simultaneous compression claim.

## Verification

Prior CI 46098318522 passed seven Rust tests, including fiber and replacement controls. New dependency-free pair-graph reverse BFS computes a minimum rank word for explicitly supplied generators, with budget and no partial optimum. Regression compares against independent subset BFS on all 729 ordered pairs of transformations on three states. CI pending. The budget counts generated graph edges and subsequent pair checks/image updates, not precise runtime or memory. No full Lean theorem.

Next: examine whether the universal rank suffix can exploit the particular replacement alphabet, or prove a barrier for universal suffix methods. Focus on the actual common word rather than further improvements to individual reset thresholds. If no credible asymptotic gain, preserve auxiliary results in a manuscript and rotate. 

Follow-up: UNIVERSAL_SUFFIX_BARRIER.md gives an exponential lower bound for universal minimum-rank words over the full legal block alphabet using prefix-pattern detectors. Does not exclude exp(O(N)) or restricted R'.
