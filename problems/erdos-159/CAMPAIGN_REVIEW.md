# Campaign review — Erdős 159

2026-11-28 UTC. Target: R(C4,K_t)=O(t^(2-c)) for an absolute c>0. Unresolved; no award, external submission or lease.

## Verification
- Mathematical CI [46092623376](https://github.com/sguzman/lemora/actions/runs/46092623376) completed successfully. Eight Rust tests; five supporting Lean lemmas. Lean axiom logs for job 140816788766 explicitly report only propext, Classical.choice, Quot.sound, with no sorryAx. This does not certify the full restricted theorems.
- Initial manuscript CI 46092623357 passed. Extended manuscript CI 46092805746 at e587edcd8ee847e7f2814a67afa109395de27efe: in_progress/pending at review. Final attribution/verification revision triggers fresh manuscript CI. No final build claim until observed.
- 33867 labeled graphs through order six, 8597 C4-free, three exact polarity independence numbers and finite quadratic arithmetic controls; no new computational frontier.

## Proof and scope audit
Rechecked the exchange argument, including the disjoint I-neighborhood condition and the two edge survival exponents; the uniform p thresholds in the aggregate relaxation; the isotropic dimension lower bound (radical and hyperbolic planes, n=1 and n=2 separate); the hereditary change of coordinates and nonzero-functional counting; the power-basis degree and dimension bounds. No immediate error identified in these informal derivations. Independent mathematical review and full Lean formalization still outstanding. Explicitly:
- Multiplicity bound m_r=O_r(k^(2-1/r)), not uniform in growing r.
- Aggregate scalar relaxation admits m=Theta(k^2/log^2 k); not a realizable graph.
- Full quadratic sum graphs alpha>=b N^(5/8). Dense induced subset result requires planarity, n>=3, and size threshold for the polynomial saving.
- Monomial and bounded ordinary degree results fix p,D; do not cover jointly growing CM indices or arbitrary Sidon sets.
- No general exponent improvement or counterexample construction.

## Prior art correction
Tait and Timmons, Independent sets in polarity graphs, SIAM J. Discrete Math. 30 (2016), DOI 10.1137/16M1057656, arXiv:1601.05058v1, Theorem 1.1 and section 2 (pp.3,5 of preprint), explicitly use the same affine sum-graph adjacency and an opposite-pair/subfield rectangle for quadratic extensions. Their result is stronger than the crude uniform constant in that case. Their Conjecture 1.2 proposes Omega(q^(3/2)) for all polarity graphs of planes of order q. Our subfield mechanism overlaps directly; bounded-index extension is elementary. Credit added to manuscript. The isotropic and bounded-degree variants may be useful but novelty is not established. Do not recommend submission without a more complete prior-art and independent proof audit.

## Disposition
Recommend parking when final manuscript verification passes. Existing routes produce restricted results but no credible present route to a universal power saving or asymptotic disproof. Revisit on a uniform high-multiplicity exchange breakthrough, new CM/Sidon construction or structural theorem, or evidence of a genuinely novel restricted theorem worth fuller formalization. This is not exhaustion or abandonment. Next queue candidate #86, after verification and formal state transition.

## Final closure
Final attribution revision CI 46092893378 succeeded; prior extension CI 46092805746 also succeeded. Campaign parked; queue advanced to #86. No external submission.
