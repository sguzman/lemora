# Pass 1 — exact sparse-half verifier

2026-11-27. Budget n<=20, one 10-minute CI job. Implemented a bitmask
verifier with exact threshold 50e>n² and independent triangle detection.
The minimum over floor(n/2)-subsets is also the minimum over all subsets
of size >= floor(n/2), by monotonicity of induced edge counts.
This matches the default-branch Lean target's rounding, not yet the
pinned declaration or original historical statement.

Controls: empty graphs, complete bipartite graph, balanced C5 blow-ups
with n=10 and 20 attaining equality, complete graph with triangles,
invalid edges, all 1024 labelled graphs on five vertices, and 64
six-vertex graphs with independent triple enumeration. Six tests
written, CI pending. No counterexample or new bound claimed.

Next: verify original problem, prize direction, and published frontier.
Investigate weighted blow-ups and a finite reduction of the half-set
minimization; do not repeat known graph census as a novelty claim.

Pass 1 CI 46071023039, job 140747717136: 6/6 tests passed. Pass 2: [weighted oracle and scalar lemma](WEIGHTED.md) implemented; new tests and Lean CI pending. Known reduction; no new conjecture bound or manuscript claim.

Weighted solver verifier job 140749888947 completed success (run 46071690109); Lean job still in progress at check. Sustained research direction: [weight-neighborhood certificate](TRANSPORT.md), proof sketch and exact tests committed; new CI pending. No novelty or solution claim.

Run 46071690109: weighted Rust verifier passed; Lean job failed at setup because cached Elan toolchain was already installed (no theorem check ran). Wrapper now checks installed toolchains and explicitly verifies the pinned version; regression prepare twice added to CI. Run 46071816675 was in progress at check. [Integer-region certificate](REGIONS.md) derived and tests written; pending CI. No novel result claimed.

Run 46071916727: integer-region Rust verifier succeeded; Lean still running when inspected. [Continuous convex-hull certificate](CONVEX.md) derived; explicit C5 control touching equality, three Rust tests and scalar Bernstein lemma written. CI pending. No new extremal theorem or novelty claim.

[Exact segment test](SEGMENTS.md) derived; Petersen witness example passes discriminant despite failing old coefficient test. Two Rust tests and scalar Lean lemma committed, CI pending. No new graph theorem claimed.

CI 46072021997: 18 Rust tests passed and all three scalar Lean lemmas passed, standard axioms [propext, Classical.choice, Quot.sound]. CI 46072149862 Rust completed success; Lean still pending at checkpoint. Pinned Formal Conjectures declaration at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 inspected; rounding and threshold match the default declaration.
[Scaled diagonal-budget hull certificate](SCALING.md) derived and two-dimensional Petersen example found, three Rust tests and Lean scalar lemma pending CI. No novelty claim.

Run 46072149862 Lean and Rust completed success; segment_deficit axiom audit passed. [Complete one-exceptional-part Petersen family](ONE_EXCEPTION.md): explicit all-ratio proof and LaTeX internal note; two Rust tests and two scalar Lean lemmas pending CI. Full graph formalization and novelty not established; manuscript not compiled.

Run 46072269622 passed both jobs, five scalar lemmas have only standard axioms. Run 46072404254 Rust passed; Lean pending at check. Complete two-exception family argument in TWO_EXCEPTIONS.md, extended LaTeX draft and Nix manuscript CI added. Two Rust tests and four Lean lemmas pending. No novelty or award claim.

Three-exception light-side theorem in THREE_EXCEPTIONS.md. All 120 support cases independently enumerated in JS; Rust exhaustive small-weight regression and Lean scalar inequality pending CI. Heavy-side argument outstanding. No novelty claim.

Manuscript CI 46072555139 succeeded (both draft PDFs compiled and artifact uploaded). Heavy-side independent-exception pattern test: exploratory 7964/8452 coverage, 488 unresolved by pattern; Rust reproduction and exact-oracle fallback pending. See HEAVY_PATTERNS.md. No full three-exception theorem.

Run 46072676056 both jobs passed; 46072803308 Lean passed, Rust regression failed incorrect expected count (actual all 8452 covered). Corrected independent JS re-run agrees. Heavy-tail proof and finite light-side support table added, new CI pending. See HEAVY_TAIL.md.

Run 46074847151: 30 Rust tests passed; Lean failed at doc-comment preceding set_option (heavy-tail scalar theorem passed). Syntax fix committed, verification pending. Continuous triangulation experiment: 70167/70196 initial cells certified in JS; 29 gaps; Rust regression pending. No complete new family theorem in this iteration.

Mixed-witness variable-total certificate derived; exploratory JS covers 14/29 initial gaps (remaining [1,0,6,8]); Rust reproduction pending. See MIXED_CELLS.md. No complete family proof.

Adaptive mixed-witness longest-edge subdivision closes 9/15 residual initial cells in exploratory JS, leaves 6 parent cells with 28 unresolved subcells. Rust independent reproduction pending. See REFINEMENT.md. No complete family proof.

**Prior-art closure:** Razborov 2022 Corollary 3.7 proves the full Petersen blow-up family by the five-star averaging argument in PRIOR_ART.md. Our family proofs are reproductions of consequences of a stronger published theorem. Retire Petersen-specific residual-cell search as a novelty target. Manuscripts relabelled; Lean averaging lemma and updated paper CI pending.

Clebsch screening: primary structural regimes reviewed, five matching partitions yield continuous sufficient certificate. Explicit unequal example outside two major bounds, negative control; 500/500 exploratory positive vectors pass, sparse search has failures. No full weighted theorem or originality claim. See CLEBSCH.md. Rust and Lean CI pending.

Optimized matching-side exact formula: all 10000 sparse sample vectors pass in JS; all seven original failures already satisfy published high-independence bound. Rust reproduction and Lean pair lemma queued. See CLEBSCH_OPTIMIZED.md. No full weighted theorem or novelty claim.

Adversarial Clebsch search found a strict counterexample to optimized matching sides (524.5 > N²/50, N=161); unrestricted optimum 387. Exact JS enumeration, Rust independent regression pending. See CLEBSCH_ADVERSARIAL.md. Not a counterexample to #128.

Low-degree support audit: degree-one maximal supports 26 (ten parity and sixteen independent), degree-two 322. Degree-two exact restricted cost 409 on adversarial weighting vs 524.5 degree one and 387 global. JS exact enumeration, Rust reproduction pending. See CLEBSCH_LOW_DEGREE.md.

Degree-two exact optimizer: 8007 masks, 40688 extensions, 3200 exploratory mutations all pass; maximum ratio 2030/(4*171²). Rust recurrence and deterministic regression pending. See CLEBSCH_PARAMETRIC.md. No universal proof.

Near-uniform range 4b<=11a has direct continuous proof; supporting CI pending. #128 parked after sustained research; no novel theorem/prize solution, see CAMPAIGN_REVIEW.md. Next #64 activation audit.
