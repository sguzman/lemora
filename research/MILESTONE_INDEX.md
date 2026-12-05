# Research milestone and manuscript index

2026-11-28 UTC. Initial ten-candidate queue and bounded reassessment complete. Eight parked, two eligibility-deferred. No full prize solution or award. Drafts are internal AI-assisted notes, not peer-reviewed publications. All eight LaTeX sources compiled in [manuscript CI 46094408968](https://github.com/sguzman/lemora/actions/runs/46094408968).

Wolfram B05 (2026-12-03): [Rule 110 gate route audit](../problems/wolfram-s-combinator/B05_RULE110_GATE.md). The published `D_NAND` polynomial matches all eight Rule 110 neighborhoods in its finite algebra but produces zero native LO contractions. A standalone Lean proof shows `spine >= 2` is preserved by S reduction and excludes reaching the polynomial's `S w` output from `G x y z`; it also excludes a spine-2-or-higher representative of `d2` in that algebra. Local Nix Rust and Lean checks passed; one-page LaTeX note built twice and was visually inspected. Exact polynomial route only; alternate encodings remain open.

Wolfram B06 (2026-12-05): [archived tower dispatch](../problems/wolfram-s-combinator/B06_ARCHIVE_DISPATCH.md) has a 32-contraction route from step 278 through 310 and uniform Lean cell-ladder theorems for every finite depth: `6n`, `6n+8`, and `6n+24`. The concrete Rust trace confirms a depth-five nest and matches exact states through step 364. New Lean results audit `[propext, Quot.sound]`; the revised nine-page LaTeX note builds and its final page was visually checked. There is not yet one Lean composition from the original step-278 input through 364. Arbitrarily large finite input nests do not show an unbounded orbit of one fixed term, machine semantics, or universality. The [literature watch](../problems/wolfram-s-combinator/LITERATURE_WATCH_2026-12-03.md) records external author claims of controller-based pure-S universality and recent related work; independent replay and prize adjudication are unknown.

| Problem | Retained milestone / manuscript | Evidence and scope |
|---|---|---|
| #647 | [Constructive audit](../problems/erdos-647/CONSTRUCTIVE_AUDIT.md) | Prime-cofactor window; no full-tail guarantee |
| #7 | [Composite fibers](../problems/erdos-7/COMPOSITE_FIBERS.md) | Necessary CRT capacity bounds; no covering or nonexistence result |
| #128 | [Fixed-direction certificate](../problems/erdos-128/paper/fixed-direction-certificate.tex) | Exact 0.026099 candidate universal upper bound; rigorous finite reweighting barrier at 0.026095; 44 Rust tests including full seven-vertex classification. Proof draft informal; Anuta attribution, novelty unconfirmed |
| #128 | [One exception](../problems/erdos-128/paper/one-exception.tex), [two exceptions](../problems/erdos-128/paper/two-exceptions.tex) | Petersen reproduction notes, subsumed by Razborov |
| #64 | [Interval-score](../problems/erdos-64/paper/interval-score.tex) | Restricted gadget/ring exclusions, 26 Rust tests, 15 supporting Lean lemmas; no general theorem |
| #470(i) | [Odd core extensions](../problems/erdos-470/paper/odd-core-extensions.tex) | Fixed-base and excess reductions, 15 Rust tests, 10 scalar Lean lemmas; no odd weird example |
| #1052 | [Unitary perfect reductions](../problems/erdos-1052/paper/unitary-perfect-reductions.tex) | Squarefree completion and basin constraints, 18 Rust tests, 14 supporting Lean lemmas; no finiteness proof |
| #470(ii), #32 | [Eligibility audit](../problems/erdos-32/RESEARCH.md) | No independently verified available prize on the unresolved variants |
| #159 | [Ramsey exchange and quadratic](../problems/erdos-159/paper/ramsey-exchange-quadratic.tex) | Restricted exchange and algebraic constructions; eight Rust tests, five supporting Lean lemmas; no universal power saving |
| #86 | [Hypercube defects and lifts](../problems/erdos-86/paper/hypercube-defects-and-lifts.tex) | Restricted lift obstructions; nine Rust tests and four supporting Lean lemmas; no general density theorem |

Strongest candidate for further independent review: #128 certificate refinement, because it includes an exact finite certificate, exhaustive classification, and an explicit mathematical argument. Its improvement is marginal, its numerical directions are attributed to Anuta, and the complete graph theorem has not been Lean-checked. Do not treat compilation or finite tests as peer review or proof of novelty. Other manuscripts are restricted/reproduction notes. Revisit triggers remain in prize-queue.json. No new research scope, external submissions, paid compute or prize claims.

## Campaign 2 — #708

- [Integer two-prime dominance manuscript](../problems/erdos-708/paper/integer-two-prime-dominance.tex): exact 2n restricted to four primes with arbitrary exponents, via classical Bruhat rank order; informal full argument, supporting Lean only, novelty and independent review pending. Build run 46097477187 succeeded (3 pages).
- [Three-prime obstruction](../problems/erdos-708/THREE_PRIME_BARRIER.md): concrete n=5, M=15 interval with exact cover 6 disproves direct three-prime integer dominance. Not a counterexample to 2n. Exact JS enumeration and elementary proof; Rust regression passed in run 46097592645.

- [Additive grouping obstruction](../problems/erdos-708/SURROGATE_BARRIER.md): rigorous asymptotic failure of bounded-size additive grouping, not a conjecture counterexample.
- [Shared-block repair](../problems/erdos-708/SHARED_BLOCK_REPAIR.md): uniform discrepancy bound, restricted n+o(n) result. Final CI 46097871981 passed: 27 Rust tests and 7 supporting Lean lemmas, all with standard axioms only.
- [#708 closure and revisit triggers](../problems/erdos-708/CLOSURE.md).

## Campaign 2 — Shallit #4

- [Replacement and rank manuscript](../problems/shallit-4/paper/replacement-and-rank.tex): polynomial auxiliary replacement O(N log²N), standard individual rank compression, exponential lower bound for full universal suffix. No improvement to full separation ratio; Rust/Lean/manuscript CI pending. Novelty unverified.

Shallit closure: Rust 11/11 passed in 46098671315; Lean and manuscript verification not yet fully confirmed (46098671315, 46098671280). [Revisit conditions](../problems/shallit-4/CLOSURE.md). No full ratio improvement.

Shallit final verification: Final CI 46098671315 passed (11 Rust tests and three supporting Lean lemmas, standard axioms only); manuscript CI 46098671280 passed (2 pages). Parked.

## Campaign 2 — #552

- [Degree and construction barriers manuscript](../problems/erdos-552/paper/degree-and-construction-barriers.tex): degree reformulation, spectral constraints, induced polarity deletion and extension barriers, modular parity. No global result; Rust, scalar Lean and manuscript CI pending. Novelty unverified.

#552 closure: Rust 9/9 passed in 46099446156; remaining Lean and manuscript CI (46099446156, 46099446347) not yet fully confirmed. [Revisit conditions](../problems/erdos-552/CLOSURE.md).

#552 final verification: Final CI 46099446156 passed (9 Rust tests and three supporting Lean lemmas, standard axioms only); manuscript CI 46099446347 passed (3 pages). Parked.

## Campaign 2 — #241

- [Signed packing and lifts manuscript](../problems/erdos-241/paper/signed-packing-and-lifts.tex): conditional residue energy, rational continuous-relaxation barrier, hierarchical and algebraic lift obstructions. No unconditional coefficient improvement. Rust, Lean arithmetic and manuscript CI pending.

#241 final verification: Final CI 46100377362 passed (9 Rust tests and three supporting Lean arithmetic lemmas, standard axioms only); manuscript CI 46100377321 passed (3 pages); Bootstrap 46100377383 passed. [Closure](../problems/erdos-241/CLOSURE.md). Parked; full argument formalization and novelty not established.

## Campaign 2 — #1191

- [Conditional stability and localization manuscript](../problems/erdos-1191/paper/stability-and-localization.tex): conditional residue, location and clique results; independent-model obstruction, no unconditional improvement. Original Rust and scalar Lean passed; final CI pending.

#1191 final verification: Final CI 46101633863 passed (7 Rust tests, 3 supporting scalar Lean lemmas with standard axioms only); manuscript CI 46101633860 passed (3 pages); Bootstrap 46101633894 passed. [Closure](../problems/erdos-1191/CLOSURE.md). Conditional results only; novelty and full analytical formalization outstanding.

## Campaign 2 — #30

- [Trimming and scalar smoothing manuscript](../problems/erdos-30/paper/trimming-and-smoothing.tex): cyclic arc deficit bounds, nonperfect slack extension, scalar defect identity and relaxation barrier, macroscopic modular collision averaging. No unconditional exponent improvement. Final CI pending.

#30 final verification: Final CI 46102170864 passed (8 Rust tests and three supporting scalar Lean lemmas with standard axioms only); manuscript CI 46102170865 passed (3 pages); Bootstrap 46102170866 passed. [Closure](../problems/erdos-30/CLOSURE.md). No unconditional improvement; full formalization and novelty outstanding.

Campaign 2 closed: [review](CAMPAIGN_2_REVIEW.md). Six ranked candidates parked, final suites sum to 71 Rust tests and 22 supporting scalar Lean lemmas. Six consolidated manuscripts compiled. No full prize solution.

## Sun A308734 — sparse-shift partial density theorem (2026-11-28 UTC)

[SPARSE_SHIFT_DENSITY.md](../problems/oeis-308734/SPARSE_SHIFT_DENSITY.md): positive proportion of n=7 mod8 have Omega(log^(3/2) N) admissible shift choices with odd primitive residuals. Informal analytic deduction from Radomskii 2025, cited sieve input not independently re-proved, full Lean proof and novelty not established. Finite controls pending. No prize resolution. Manuscript planned after conditioned variance checkpoint.

Sun A308734 follow-up: [weighted variance](../problems/oeis-308734/WEIGHTED_VARIANCE.md), [analytic draft](../problems/oeis-308734/paper/sparse-shifts.tex). Explicit limiting second-moment characterization and mod3 conditional variance barrier. Full formalization and novelty outstanding; CI pending.

Sun follow-up: [periodic approximation](../problems/oeis-308734/PERIODIC_APPROXIMATION.md), exact weighted L² limit and exceptional-set transfer. Positivity remains unresolved; full analytic formalization and novelty pending. Manuscript updated.

Sun follow-up: [cylinder coverage](../problems/oeis-308734/CYLINDER_COVERAGE.md), quantitative L² tail and positive density in every compatible cylinder. Full formalization and novelty pending; no density-one claim.

Sun follow-up: [posterior collisions](../problems/oeis-308734/POSTERIOR_COLLISIONS.md), exact relative update and sufficient positivity criterion. Summability and exceptional-prime handling unproved; full formalization and novelty outstanding.

Sun follow-up: [polynomial collapse](../problems/oeis-308734/POLYNOMIAL_COLLAPSE.md). All-prime collision bound and necessary extinction alternative; no density-one proof. Full analytic formalization and novelty outstanding.

Sun A308734 follow-up: [conditional density-one theorem](../problems/oeis-308734/CONDITIONAL_DENSITY_ONE.md). Surviving extinction requires infinitely many severe drops at exceptional inert double-Wieferich primes. Absence of these primes implies relative-density-one existence on 7 mod8. Explicit unproved hypothesis; no pointwise solution, independent review, full Lean proof or novelty confirmation. Manuscript extended.

Sun follow-up: [three-exponent density extension](../problems/oeis-308734/THREE_EXPONENT_DENSITY.md). Conditional global lower density 5/6 under absence of triple-Wieferich inert primes; density one under absence of double-Wieferich inert primes; explicit bound under summability. No unconditional density-one or pointwise claim; full formalization and novelty unverified.

Sun follow-up: [isolated order factors](../problems/oeis-308734/ISOLATED_ORDER_FACTORS.md). Unconditional posterior lower ratio at an explicit class of primes, narrowing the conditional density-one hypothesis. Full formalization, general distribution and novelty unverified.

Sun follow-up: [non-isolated order factors](../problems/oeis-308734/NONISOLATED_ORDER_FACTORS.md). Conditional posterior ratio bound with inert deletions and independently integrated split distortion; no general positivity claim, full formalization and novelty outstanding.

Sun follow-up: [pointwise character sum](../problems/oeis-308734/POINTWISE_CHARACTER_SUM.md), bounded-error uniform character reduction; no signed-tail lower bound. Six supporting elementary Lean drafts, axiom audit pending. Novelty and full proof unverified.

Sun follow-up: [greedy CRT barrier](../problems/oeis-308734/GREEDY_CRT_BARRIER.md), strengthened necessary exponent growth, informal proof using Mertens in progression, finite regression pending; no novelty or full proof.

Sun follow-up: [pointwise parity sieve](../problems/oeis-308734/POINTWISE_PARITY_SIEVE.md), uniform partial-sieve lower bound for logarithmic boxes subject to finite principal-unit hypotheses. Large-prime covering unresolved, full formalization and novelty outstanding.

Sun follow-up: [large-prime separation](../problems/oeis-308734/LARGE_PRIME_SEPARATION.md), elementary graph bound and exact private-prime barrier, no global existence result. Corrected nine-lemma Lean audit passed; analytic formalization and novelty outstanding.

Sun follow-up: [near-square barriers](../problems/oeis-308734/NEAR_SQUARE_BARRIERS.md), density-zero restriction on small-free-root methods and reduction of polynomial fixed norm changes to linear similarities. No conjecture counterexample or novelty claim.

Sun follow-up: [rational descent barriers](../problems/oeis-308734/RATIONAL_DESCENT_BARRIERS.md), elementary rational-grid lemma and two-square denominator reduction; no claim to classify arbitrary adaptive identities, full formalization and novelty unverified.

## Campaign 3 closure and Campaign 4 activation

[Sun closure](../problems/oeis-308734/CLOSURE.md): 36 Rust tests, nine verified supporting Lean declarations, conditional analytic drafts and restricted barriers. No full proof, novelty or prize. [Wolfram W0](../problems/wolfram-s-combinator/RESEARCH.md): sponsor scope and new prior-art audit, no independent research solution claimed.

Wolfram W0: [controller audit](../problems/wolfram-s-combinator/CONTROLLER_AUDIT.md), exact source boundaries and elementary leaf-split regular-event / bounded-size S reachability deductions. No original prize solution or novelty claim; independent source build outstanding.

Wolfram W1: [independent rewrite model](../problems/wolfram-s-combinator/REWRITE_MODEL.md), twelve Rust tests and ten Lean drafts pending CI. Infrastructure, no novelty or prize claim.

Wolfram W2-A: [regular separator certificates](../problems/wolfram-s-combinator/REGULAR_SEPARATORS.md), [manuscript](../problems/wolfram-s-combinator/paper/regular-separators.tex). Exact finite-algebra one-step analysis, no general reachability decision or novelty claim; new CI pending.

Wolfram W2-B: [bounded slices](../problems/wolfram-s-combinator/BOUNDED_SLICES.md), restricted exact decision theorem and explicit separators, finite language bound implementation. No novelty or prize claim.

Wolfram W2-C: [Zachos regular events](../problems/wolfram-s-combinator/ZACHOS_EVENTS.md), exact finite-macro-state algorithm for a unique infinite orbit. Prior orbit formula acknowledged; no general universality or novelty claim, supporting CI pending.

Wolfram W2-D: [tower configuration safety](../problems/wolfram-s-combinator/ZACHOS_CONFIGURATIONS.md), effective regular safety languages and complete separators on an infinite regular domain. Prior orbit attributed, general reachability and novelty unverified.

Wolfram W2-E: [compositional domains](../problems/wolfram-s-combinator/COMPOSITIONAL_DOMAINS.md), restricted exact regular backward-event languages with guarded duplication; supporting verification pending, no general universality or novelty claim.

Wolfram W2-F: [protected skeletons](../problems/wolfram-s-combinator/PROTECTED_SKELETONS.md), exact conditional symbolic projection theorem and regular-domain extension, specialized head activation solver. Novelty and general reachability unverified.

Wolfram W2-G: [symbolic certification](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md), exact finite protected closure criterion using prior normalization theorem and implemented budgeted explorer. No general event decision or novelty claim.

Wolfram W2-H: [checked divergence filters](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-h--checked-algebraic-divergence-filters-2026-11-28-utc), exact normal-form state closure and largest normal-form-free forward-closed union of realized states for an arbitrary finite algebra. Rust implementation and four tests pending CI. Published normalization table transcription failed consistency checks and was discarded; no exact table integration or novelty claim.

Wolfram W2-I: exact published normalization table recovered and checked (59,319 root equations; normal form states precisely 0..37). [Single-path finite protection](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-i--exact-normalization-integration-and-single-path-protection-2026-11-28-utc) follows from persistent unsafe subtrees and confluence. Rust implementation, five new regressions pending CI. Completeness of normalization is attributed to Waldmann, novel status of single-path criterion unverified.

Wolfram W2-J: [decorated infinite tower protection](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-j--protection-on-infinite-decorated-zachos-configurations), exact active-vs-frozen mark classification. Independent 775 marked pair controls passed; Rust tests and four Lean drafts awaiting CI. Full proof informal, novelty unverified.

Wolfram W2-K: [cofinal exposure semidecision](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-k--cofinal-exposure-semidecision), complete-development trajectory detects every reachable unsafe state, including nonnormalizing terms. 3,998 independent parallel triangle checks passed; three Rust tests and six supporting Lean drafts pending CI. Standard cofinality technique, no general infinite safety decision or novelty claim.

Wolfram W2-L: [regular finite protected closure via probe](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-l--regular-finite-protected-closure-via-a-normalization-probe), exact 39-state recognizer with hole state 30 and linear traversal, plus sound regular permanent protection class for infinite frozen compositions. Independent 20,134 small templates, zero discrepancies; four Rust tests pending. Full proof informal and novelty unverified; published normalization attributed.

Wolfram W2-M: [regular substitution-closed perpetual protection](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-m--regular-substitution-closed-perpetual-protection), exact state-mask recognition of larger sufficient invariant, strictly extends frozen composition via active duplication of infinite marked components. 20,134 independent template controls and 273 outgoing certified steps, zero violations; Rust tests pending. General completeness and novelty unverified.

Wolfram W2-N: [exact multi-constant safety kernels](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-n--exact-multi-constant-safety-kernels), maximal inductive safe union for arbitrary finite algebra and equivalence with regular separator existence. Independent 3,873 templates / 432 reductions reproduced exact example relation; search of 90,316 uncertified protected single-hole candidates found no one-step predecessor witness outside C. Three Rust tests pending; no completeness or novelty claim.

Wolfram W2-O: [exact two-sided invariance](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-o--exact-two-sided-invariance-of-the-compositional-certificate). Exhaustive reachable 51-state summary algebra, 132,651 root triples and 35 contextual pairs with zero membership crossings; minimized 19-state algebra satisfies all 6,859 S identities. Independent JS checks; three Rust tests unexecuted. Rules out predecessor separation from C at any size; completeness of C for permanent protection unresolved.

Wolfram W2-P: [independent marking reduction](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-p--independent-marking-reduction). Both actual perpetual protection and the 19-state compositional certificate decompose over single initial marked occurrences; exhaustive 101-state triple product / 10,201 ordered applications gives zero acceptance equivalence violations. Diagnostic locates uncertified marks with finite context maps. Three Rust tests unexecuted; full formalization and novelty unverified.

Wolfram W2-Q: [simultaneous origin exposure](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-q--simultaneous-origin-exposure-on-one-pure-trajectory). One pure complete-development orbit semidecides all initial marked exposures; immutable hash-consed provenance DAG shares duplicated labeled subtrees. Independent 197 pure trees / 1,275 single-mark projections, zero discrepancies through eight rounds. Two Rust tests unexecuted; general completeness and novelty unresolved.

Wolfram W2-R: [counterexample to compositional completeness](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-r--counterexample-to-completeness-head-divergent-shielding). A nine-leaf single-mark term rejected by C reduces to a permanently protected QQQ-shielded form. Proof uses contextual closure of the attributed Waldmann QQQ criterion and confluence; independent mask rejection checks. 1,834 unresolved origins from bounded provenance search, only first settled here. Rust tests unexecuted; no external novelty or prize claim.

Wolfram W2-S: [regular head-shield extension](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-s--regular-safety-with-a-finite-head-divergence-kernel), 37 reachable head-summary states, 239 exact contextual pairs, 18-state head kernel. Both prior counterexamples certified directly; 134 additional certificates among 92,755 divergent single-origin markings through eleven leaves, no losses. Rust tests unexecuted; general completeness and novelty unresolved.

Wolfram W2-T: [certified predecessors and exact regular one-step preimages](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-t--certified-predecessors-and-exact-regular-one-step-preimages). Both remaining nine-leaf hard cases reach G-certified descendants in 10/11 head contractions; G incomplete but bounded backward extension improves it. Exact regular one-step preimage summary; independent 3,873 templates / 432 contextual contractions, zero mismatches. Rust tests pending; no unbounded regularity or novelty claim.

Wolfram W2-U: [materialized bounded backward closures](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-u--materialized-regular-backward-closures-and-growth). G has 225 reachable states, minimum 26; first reflexive preimage 1,379 reachable states, minimum 57; strict inclusion verified. Second construction capped at 1,500 states, no stabilization result. Generic Rust materialization and exact closure test committed; tests unexecuted. Independent 81-state control matched 3,873 templates and 432 contractions.

Wolfram W2-V: [contextual dominance compression](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-v--contextual-implication-and-exact-antichain-compression). First compressed preimage 776 raw/57 minimal, second 3,494 raw/166 minimal, both five backward crossings. Strict growth through third extension certified without materializing G3; two concrete nine-leaf boundary witnesses. Rust tests pending; no perpetual growth or completeness claim.

Wolfram W2-W: [unbounded minimum entry distance](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-w--unbounded-minimum-entry-distance-under-frozen-composition). Heredity of G and exact additive entry distance under frozen S u v give a regular family T_n of distance n, proving strict G_k inclusion for every k. Independent BFS controls n=1..6; Rust tests unexecuted. Nonstabilization does not imply nonregularity of the union. No general completeness or novelty claim.

Wolfram W2-X: [compositional regular safety closure](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-x--compositional-closure-of-regular-safety-certificates). Generic substitution closure of regular permanently protected skeletons is sound and regular without finite-closure premise. J1 has 53 reachable compressed states, minimum 52, zero forward and 17 backward crossings. Contains unbounded-delay T_n family, not contained in any fixed G_k. Two Rust tests unexecuted; no completeness or novelty claim.

Wolfram W2-Y: [second alternating safety extension](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-y--second-alternating-regular-safety-extension). J2 minimum 168 states, zero unsafe accepting states and forward crossings, 79 backward crossings; strict enlargement through J3 established, third construction capped at 4,000 states. Rust regression pending; no eventual stabilization or completeness claim.

Wolfram W2-Z: [equality of unbounded closures](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-z--equality-of-the-unbounded-ordinary-and-alternating-closures). Exact 26-pair product verifies Comp(G)=G; substitution closure of Pre*(G) then proves ordinary and alternating unions coincide. Concrete nine-leaf J2/J3 separator extracted. Two Rust tests unexecuted; B regularity, completeness and novelty unresolved.

Wolfram W2-AA: [single-origin characterization](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-aa--single-origin-characterization-of-the-unbounded-closure). Exact G mark-independence audit: 136 reachable triples, 18,496 ordered applications, zero violations. B=Pre*(G) decomposes over initial marks by protected lifting and confluence; regularity/decidability equivalent to its single-mark restriction. Rust tests pending; no completeness or novelty claim.

Wolfram W2-AB: [simultaneous classification](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-ab--simultaneous-exposure-and-entry-into-g). All 17,636 origins of 1,800 divergent pure inputs through ten leaves resolved (329 certified, 17,307 exposed); B matches safety at this finite size. Three head-summary exclusion products have empty kernel, inconclusive generally. Rust tests unexecuted.

Wolfram W2-AC: [exhaustive frontier through twelve leaves](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-ac--exhaustive-frontier-through-twelve-leaves). 426,575 divergent origins at sizes 11–12, 409,952 exposed, 16,617 certified, six unknown despite targeted deeper runs. Exact candidate queue preserved; opt-in Rust regression unexecuted. No completeness claim at sizes 11–12.

Wolfram W2-AD: [strict counterexample to unbounded certificate completeness](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-ad--a-permanently-protected-expression-outside-the-unbounded-closure). F3 is permanently protected by unique-redex macro recurrence but every descendant rejects G (two-state V grammar image). Thus F3 outside Pre*(G), all finite G_k/J_k and their common union. Independent finite calculation and five macro controls; Rust tests unexecuted. General decision and novelty unresolved.

Wolfram W2-AE: [regular F3 recurrence certificate](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-ae--a-regular-inductive-certificate-for-the-f3-recurrence). Explicit regular grammar, 25 reachable states / 23 minimal, zero unsafe accepting states and forward crossings. Accepts F3 outside the prior unbounded certificate; other five frontier cases not directly accepted. Rust test unexecuted.

Wolfram W2-AF: [remaining frontier head macros](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-af--remaining-frontier-head-macros-and-side-obligations). Exact five/six-step F1/F5 infinite protected head recurrence and three-step side recurrence with QQQ base. 70 independent identity checks. Does not establish contextual safety; five candidates remain unknown. Rust tests unexecuted.

Wolfram W2-AG: [head-observation characterization and full twelve-leaf classification](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-ag--head-observation-characterization-and-resolution-of-the-frontier). Parallel head factorization proves exact observation safety; phase class resolves F1/F2/F4/F5/F6. All six frontier cases protected, full classification through twelve leaves. 40,026 parallel pair checks and 335 phase checks. Rust tests unexecuted; B still incomplete by F3.

Wolfram W2-AH: [finite independent-tower observation certificate](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-ah--finite-observation-certificate-for-independent-towers). 37 reachable/24 minimal states, 22 head and 177 argument pairs, zero observation violations; three ordinary forward crossings (not ordinary inductive). Rust audit/table committed, test unexecuted.

Wolfram W2-AI: full observation equivalence Lean draft in [Foundation.lean](../problems/wolfram-s-combinator/Foundation.lean); sixteen declarations added to CI axiom audit. Commits faaabe625b4c61bfc70af59f9bb9e6c664b63c7b, 179effa6a0b211e452cc9b7560c2169762b59b9e, f40ab085cf846e556fd314a36756160a8b91067d. Draft only, no kernel execution or novelty claim.

Wolfram W2-AL: verified full observation equivalence (Lean 60/60 axiom audit, no forbidden axioms) and Rust suite (102 passed, 1 ignored). [CI run](https://github.com/sguzman/lemora/actions/runs/46163889271), [merge](https://github.com/sguzman/lemora/commit/73191583c5fec3a73871c1f2902e41bf1355fbae). Main proof/code/workflow identical to tested head. General prize problem and F3 full formalization unresolved.

Wolfram W2-AN: [exhaustive Rust CI](https://github.com/sguzman/lemora/actions/runs/46164309258) reproduced all W2-AC counts and six residual origins; internal PR #2 closed unmerged. Generic symbolic certificate and explicit F3 protection proof drafted, [verification PR #3](https://github.com/sguzman/lemora/pull/3) pending. F3 exclusion not yet formalized.

Wolfram W2-AO: exact finite F3 exclusion product, 60 reachable states /55 contextual pairs, 3 accepting pairs, zero crossings; 23-state minimum. Rust regression committed; F3 Lean certificate construction checked, final seed elaboration fix pending CI. [Proof notes](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-ao--finite-product-exclusion).

Wolfram W2-AP: [CI run](https://github.com/sguzman/lemora/actions/runs/46165079479) passed 103 Rust tests and 66 Lean axiom checks. F3 permanent protection kernel verified (propext only), [merged](https://github.com/sguzman/lemora/commit/b5e7983b7753ac73d5035fbfc0fcd86b7bf99ef5). Exclusion proof draft staged but not compiled.

Wolfram W2-AS: [CI](https://github.com/sguzman/lemora/actions/runs/46165998989) passed 104 Rust tests, 75 Lean axiom outputs. F3 literal-table exclusion kernel verified; exact Rust correspondence with materialized G passed. [Merge](https://github.com/sguzman/lemora/commit/b7b17e08542e89ab52ddaefc3820f397cc26df7c). Updated manuscript, compilation pending; high-level Lean correspondence remains.

Wolfram W2-AX: [CI](https://github.com/sguzman/lemora/actions/runs/46167872561) passed 104 Rust tests and 88 Lean axiom outputs. High-level G correspondence and F3 compositional exclusion kernel verified for fixed normalization/head tables; [merge](https://github.com/sguzman/lemora/commit/eb3543dcc6098a78f2f09cd3cf7c2c06e28d9e91). [Updated manuscript build](https://github.com/sguzman/lemora/actions/runs/46169542297) passed. Head-kernel provenance pending.

Wolfram W2-BA–BC: [proof notes](../problems/wolfram-s-combinator/SYMBOLIC_CERTIFICATION.md#w2-ba--unified-regular-certificates-and-independent-origin-extension), 84-state unified observation certificate, 55-state compositional fixed point and exact independent-origin equivalence; explicit nine-leaf strict head predecessor. [Push CI](https://github.com/sguzman/lemora/actions/runs/46170898142) passed 107 Rust tests and 88 existing Lean axiom outputs. [Integration PR #7](https://github.com/sguzman/lemora/pull/7) pending; new results are independently finite-checked/analytically justified, not newly formalized in Lean. No completeness or official submission claim.
