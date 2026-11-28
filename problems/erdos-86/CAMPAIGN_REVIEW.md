# Campaign review — Erdős 86

2026-11-28 UTC. Exact target: eventually every hypercube subgraph of density >=1/2+epsilon contains a 4-cycle. Unresolved. No award, lease or external submission.

## Audit and verification
- Prior mathematical run 46093594533 verifier job 140819842179 passed nine Rust tests, including 65,536 regular matching-superset selections. Earlier complete run 46093471399 passed eight tests and four scalar/sign Lean lemmas.
- Corrected face-incidence lemma and consolidated manuscript committed at 599991686ee76ab702d6086a468fba91dee46d28. Final mathematical run 46093697628 and manuscript run 46093697621: [{"name":"lean","status":"in_progress","conclusion":null},{"name":"verifier","status":"completed","conclusion":"success"}]; manuscript in_progress/pending at review. Do not assert final verification before confirmed.
- Rechecked signed-field identity (all four sign cases including full squares); rooted-star budget and local mixture moments; parallel palette intersection criterion; weighted telescoping restriction; uniform endpoint distribution for regular spanning supersets; high/low balance. No immediate error identified in these informal arguments. Full graph theorems have not been Lean-formalized or independently reviewed.
- Finite controls certify implementations and examples, not asymptotic claims.

## Literature and attribution
Baber arXiv:1201.3587v2 reports the unrestricted 0.60318 upper bound. Thomason–Wagner's earlier 0.62256 and Chung's 0.62284 are already stronger than our elementary 2/3 asymptotic rooted-star estimate. Minamo Minamoto arXiv:2603.29127v5, abstract and sections 2 and 6 (HTML, https://arxiv.org/html/2603.29127v5), explicitly attributes the fully frustrated field identity and small-dimensional values to Derrida, Pomeau, Toulouse and Vannimenus (1979), Marinari, Parisi and Ritort (1995), and Laplante et al. (graph formulation). Treat the odd-square bound as classical. Wang arXiv:2611.14906 is a reported newer odd-square result; direct arXiv abstract fetch was unavailable in this pass, earlier indexed abstract available. No full proof audit. The Q2-free process (arXiv:1804.09029) is a different random-saturation route; its published lower scale does not supply a fixed-gap construction. Limited searches for block palette and weighted product restriction methods did not locate a direct match, but this is not a novelty determination. Do not submit on this basis.

## Result boundaries
1. General signed-field identity and sufficient condition p0-popp=o(1); no proof of that condition.
2. The explicit 60%-density local mixture satisfies face/parity and signed-field constraints but violates a global star-moment condition. Not a feasible global graph or a full SDP obstruction.
3. Two-palette parity lifts with max block size o(n) cannot give fixed excess; empty palettes allowed in the stated size>=2 regime.
4. Arbitrary parity palettes, or arbitrary vertex-dependent selections contained in regular block unions, obey a weighted upper bound in terms of union densities. Low-density unions excluded; dense/irregular unions remain.
5. High/low balance forces low palettes in hypothetical fixed-gap lifts; does not contradict their existence.

## Disposition and revisit triggers
Recommend parking after final mathematical and manuscript verification. No credible currently actionable route to a universal density <=1/2 or a fixed-gap asymptotic construction was found. Revisit with a new global bound on the signed defect difference, tractable stronger flag-algebra certificate, dense-union lift architecture or verified new literature. No blind finite search. The initial queue screening then finishes; reassess all parked and eligibility-deferred candidates against their revisit triggers as mandated by the roadmap, rather than creating new scope or automatically retrying each indefinitely.

## Final closure
Final mathematical CI 46093697628 and manuscript CI 46093697621 succeeded. Four supporting Lean lemmas audited in job 140820166318; only standard axioms, no sorryAx. Nine Rust tests passed. Campaign parked, initial queue screened; queue-wide reassessment remains pending.
