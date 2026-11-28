# Prize research roadmap — campaign 2

2026-11-28 UTC. Owner directed a new queue prioritizing plausible mathematical openings, especially cash rewards. First campaign is closed and archived unchanged. This is an activation shortlist, not a verified collection of currently payable bounties or predictions of success.

Score (0–3 each): opening (4×), tractability (3×), evidence of frontier (2×), eligibility confidence (1×); cash reward informs ties and candidate inclusion, never overrides a clear absence of a route. Scores are judgmental, not success probabilities. Lower-ranked candidates may be promoted if an actual new method emerges.

| Rank | Candidate | Historical/listed reward | Priority score / 30 | Concrete opening |
|---:|---|---|---:|---|
| 1 | [Erdős–Surányi interval-product cover](https://www.erdosproblems.com/708) | USD 100 | 29 | Audit exact historical at-most statement and new claims; reconstruct valuation-cover/hall reductions, target dense M<8n^3 and asymptotic (2+o(1))n |
| 2 | [DFA versus NFA word-separation gap](https://cs.uwaterloo.ca/~shallit/talks.html) | GBP 50 | 26 | Read original 2014 problem slides and Nicol preprint; check exact requested ratio, award coverage and current record |
| 3 | [C4–star Ramsey deficit](https://www.erdosproblems.com/552) | USD 100 | 23 | Use C4-free maximum-minimum-degree equivalence, polarity/projective-plane constructions, degree constraints and integer rounding; seek infinite families or bounded-deficit obstruction, not just exact finite values. |
| 4 | [Asymptotic B3-set size](https://www.erdosproblems.com/241) | USD 100 | 22 | Audit Green's combinatorial-to-autoconvolution reduction and White 2024; seek stronger inequalities using B3-specific structure or scalable constructions with constant >1 |
| 5 | [Infinite Sidon set density obstruction](https://www.erdosproblems.com/1191) | USD 1000 | 19 | Audit published liminf inequality; analyze equality/stability in scale energy and cross-scale differences |
| 6 | [Finite Sidon-set error term](https://www.erdosproblems.com/30) | USD 1000 | 15 | Audit upper and lower directions separately, modern diameter inequalities, and possible structured families |

## Candidate briefs
### 1. Erdős–Surányi interval-product cover

Frontier: Chen reports g(n)<=12n and g(n)<=2n for max(A)>=8n^3; recent finite g(4)=5, g(5)=6 and Nov 27 partial preprint need audit.

First pass: Audit exact historical at-most statement and new claims; reconstruct valuation-cover/hall reductions, target dense M<8n^3 and asymptotic (2+o(1))n. Avoid duplicating finite records. No pinned Lean file (404); state local exact target after source audit.

Pinned target: Not present/verified; source-first statement required.

Sources: <https://erdosproblems.ai/problems/708> · <https://github.com/chy4pro/erdos-708-explicit-upper-bounds> · <https://aixiv.science/abs/aixiv.261127.000002> · <https://aixiv.online/problems/erdos-708>

### 2. DFA versus NFA word-separation gap

Frontier: Sponsor records John Nicol's partial result (arXiv:2608.30928); direct abstract unavailable in search. Historical £50 listing.

First pass: Read original 2014 problem slides and Nicol preprint; check exact requested ratio, award coverage and current record. Enumerate canonical DFA/NFA only for diagnostic bounds; seek structural separation family or asymptotic inequality. No external contact.

Pinned target: Not present/verified; source-first statement required.

Sources: <https://prizeproblems.org/problems/121/> · <https://arxiv.org/abs/2608.30928>

### 3. C4–star Ramsey deficit

Frontier: Recent reported finite value 46 does not resolve unbounded deficit. Exact pinned second question: for all c>0 infinitely many n satisfy R(C4,S_n)<=n+sqrt(n)-c.

First pass: Use C4-free maximum-minimum-degree equivalence, polarity/projective-plane constructions, degree constraints and integer rounding; seek infinite families or bounded-deficit obstruction, not just exact finite values.

Pinned target: FormalConjectures/ErdosProblems/552.lean@9097e2f90e66d2f6244209cb1c07f7120d17ec53

Sources: <https://erdosproblemaday.com/day/552-c4-star-46-vertex-witness>

### 4. Asymptotic B3-set size

Frontier: Pinned theorem f(N)~N^(1/3); Bose–Chowla lower bound and Green/White upper constant about 1.5155. Recheck latest record.

First pass: Audit Green's combinatorial-to-autoconvolution reduction and White 2024; seek stronger inequalities using B3-specific structure or scalable constructions with constant >1. Finite search only to test mechanisms.

Pinned target: FormalConjectures/ErdosProblems/241.lean@9097e2f90e66d2f6244209cb1c07f7120d17ec53

Sources: <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/241.lean>

### 5. Infinite Sidon set density obstruction

Frontier: Question i: liminf A(x)*sqrt(log x)/sqrt(x)=0 for every infinite Sidon set. Existing upper bound by constant; July work on infinite Sidon-type sets and recent diagnostics.

First pass: Audit published liminf inequality; analyze equality/stability in scale energy and cross-scale differences. Treat part ii construction as related reserve, not a second reward.

Pinned target: FormalConjectures/ErdosProblems/1191.lean@9097e2f90e66d2f6244209cb1c07f7120d17ec53

Sources: <https://erdosproblemaday.com/report/1191> · <https://arxiv.org/abs/2607.20753>

### 6. Finite Sidon-set error term

Frontier: Pinned target h(N)=sqrt(N)+O_epsilon(N^epsilon) for every epsilon>0; both lower and upper error matter. Pinned record upper sqrt(N)+0.98183N^(1/4)+O(1). Recheck newer results.

First pass: Audit upper and lower directions separately, modern diameter inequalities, and possible structured families. Avoid spending effort solely on the N^(1/4) constant unless there is a route to exponent progress.

Pinned target: FormalConjectures/ErdosProblems/30.lean@9097e2f90e66d2f6244209cb1c07f7120d17ec53

Sources: <https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB30%C2%BB/>


## Excluded and reserve
- erdos-43: Reported disproof; residual variants not assumed prize-eligible.
- erdos-633: Zhang April 2026 solution paper; exclude pending any specific unresolved prize-bearing variant.
- erdos-123: Formal-conjectures main marks general theorem solved.
- erdos-126: September square-root prime-support claim would resolve exact target; no priority until independent status changes.
- erdos-18: Both questions have substantial resolution claims; first prize question has explicit polyloglog bound claim.
- nanongkai-cut-query: Sponsor directly marks solved and discontinued €5 sub-bounties.
- Reserve Erdos1191.erdos_1191.parts.ii: Related stronger infinite construction, shared/uncertain $1000 offer; activate only on concrete construction route.
- Reserve erdos-710: Potential interval matching follow-up to #708; asymptotic problem not a finite record prize; original INR terms and exact definition need audit.
- Reserve erdos-711: One question reportedly solved by van Doorn; isolate unresolved first question and prize terms before selecting.

Primary discovery: https://lefttosolve.com/prizes, https://erdos.vercel.app/, https://prizeproblems.org/. These disagree or lag: direct sponsor page https://sites.google.com/site/dannanongkai/open marks cut-query prize solved; Shallit's live talks page reports partial result on #4, not confirmation of continued payout. Original Erdős pages blocked in direct retrieval, indexed snippets and secondary dossier sources used. External claims not independently proof-audited. #708 November 27 aiXiv lead abstract retrieval failed; inspect exact source before asserting any new bound. No prize payment guaranteed; see https://www.combinatoricsfoundation.org/erd%C5%91s-problems. No lease or submission authorized. New work starts with #708 activation, not an assumed proof.

2026-11-28 UTC: #708 activated. Frontier claims and exact worst-window pattern reduction in [dossier](../problems/erdos-708/RESEARCH.md) and [valuation patterns](../problems/erdos-708/VALUATION_PATTERNS.md). Next exact Rust controls and deeper intermediate-regime literature audit.

2026-11-28 UTC: #708 research passes consolidated in [closure](../problems/erdos-708/CLOSURE.md). Final shared-block CI 46097871981 not fully verified; follow up before considering verification closed. Last fully completed run 46097688551 passed (25 Rust tests and 7 supporting Lean lemmas). Shallit #4 primary prize statement and updated lower bound screened in [dossier](../problems/shallit-4/RESEARCH.md). Ready after final #708 verification.

2026-11-28 UTC: Final CI 46097871981 passed: 27 Rust tests and 7 supporting Lean lemmas, all with standard axioms only. #708 parked with concrete revisit triggers; Shallit #4 active. Directional NFA convention and exact-length gap audited from indexed Nicol sections; full diagonalization proof remains to inspect. Elementary determinization/Chase upper consequence recorded, not a new claim.

2026-11-28 UTC: Shallit auxiliary results consolidated, Rust 11/11 passed in 46098671315; Lean and manuscript verification not yet fully confirmed (46098671315, 46098671280). #552 screened with exact minimum-degree reformulation in problems/erdos-552/RESEARCH.md. Activate after final Shallit verification.

2026-11-28 UTC: Final CI 46098671315 passed (11 Rust tests and three supporting Lean lemmas, standard axioms only); manuscript CI 46098671280 passed (2 pages). Shallit parked; #552 activated. Polarity deletion obstruction and prime-order Rust diagnostic added; general degree problem remains open.

2026-11-28 UTC: #552 consolidated, Rust 9/9 passed in 46099446156; remaining Lean and manuscript CI (46099446156, 46099446347) not yet fully confirmed. #241 screened: pinned target, Rechnitzer 2026 autoconvolution and November 2026 ill-distribution result. Activate after final #552 checks.

2026-11-28 UTC: Final CI 46099446156 passed (9 Rust tests and three supporting Lean lemmas, standard axioms only); manuscript CI 46099446347 passed (3 pages). #552 parked; #241 active. Green signed triple bound reproduced via direct smoothing. No improved upper constant.


2026-11-28 UTC: Final CI 46100377362 passed (9 Rust tests and three supporting Lean arithmetic lemmas, standard axioms only); manuscript CI 46100377321 passed (3 pages); Bootstrap 46100377383 passed. #241 parked with [closure](../problems/erdos-241/CLOSURE.md). #1191(i) activated after pinned target and indexed source screening. Exact historical proof and prize scope pending. Next short-difference packing and scale-energy audit.

2026-11-28 UTC: #30 pre-screened while #1191 final CI pending. October/November 2026 coefficient updates and exact Singer arc moments documented in [dossier](../problems/erdos-30/RESEARCH.md). No activation yet.

2026-11-28 UTC: #1191 Final CI 46101633863 passed (7 Rust tests, 3 supporting scalar Lean lemmas with standard axioms only); manuscript CI 46101633860 passed (3 pages); Bootstrap 46101633894 passed. Parked with [closure](../problems/erdos-1191/CLOSURE.md). #30 activated, final ranked candidate. Next Singer arc controls and upper smoothing audit.

2026-11-28 UTC: #30 Final CI 46102170864 passed (8 Rust tests and three supporting scalar Lean lemmas with standard axioms only); manuscript CI 46102170865 passed (3 pages); Bootstrap 46102170866 passed. Parked with [closure](../problems/erdos-30/CLOSURE.md). All six ranked candidates assessed; [campaign review](CAMPAIGN_2_REVIEW.md) records no concrete actionable new direction. Campaign 2 complete, execution paused.
