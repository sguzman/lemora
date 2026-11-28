# Fixed-certificate slack audit

2026-11-28 UTC. External source: Cristian George Anuta, [pinned repository](https://github.com/Eno654/erdos-128-sparse-halves-lean4/tree/b3f4fbaede8153b255845263975b750a5a3776a3), Apache-2.0. Read PointwiseIneq.lean, Certificate7Data.lean, Certificate7.lean, BlowupFlag.lean, BlowupSos.lean, and Graph7Bridge.lean (selected bridge and final proof portions). The external theorem remains independently un-replayed in Lean. This audit does not claim ownership of that certificate.

The source combines six weighted pointwise inequalities with four SOS blocks of total rank 18. The symmetric union-neighborhood H_t inequalities use t=1/10 and 7/50, weighted by one-exclusive-neighbor and common-neighbor events respectively. General H_t is proved for every positive rational parameter assuming a graph has no sparse half at beta=p/q. Its proof uses two fractional half weights on a subset and its complement (when the subset has size <=n/2), or a uniform fraction on the subset (when larger), plus a nonnegative square times the global edge-density gap. No new independent H_t proof here.

## Exact slack test
Transcribed the 107 canonical graph rows and signed SOS weights, evaluated K7 directly for all 5040 permutations per graph in independent JavaScript BigInt arithmetic. With beta=(261-delta)/10000 each graph's summed kernel is B_i+delta*S_i. The pointwise coefficients are affine in beta; keep the same SOS and positive multipliers. At delta=0 the maximum B_i=-11548783290688 at row 32, matching twice the published margin 5774391645344. The limiting row for positive slopes is row 12: B=-12274324669320, S=1981443574656000. Its exact ratio -B/S is about 0.0061946375 (numerator units, not the density coefficient). All 107 rows remain strictly negative at delta=1/200, i.e. beta=52199/2000000=0.0260995. At delta=1, 99 rows fail strict negativity; the fixed coefficients are near their limit.

The all-graph negativity of the modified kernel, together with generalized pointwise positivity and the original finite blow-up/collision argument, would yield a tiny improved bound. To convert this into a verified theorem, check full graph classification and the exact bridge, rational rescaling of the entire kernel (including SOS), collision constant and blow-up size; no full proof or novel published result yet. The limiting ratio is strict-bound endpoint for this fixed family, not an optimum across certificates. The original external proof has not been independently kernel-checked by Lemora.

A dependency-free Rust test reimplements all permutation sums, verifies exact margin and limiting row, and asserts scaled negativity at delta=1/200. CI pending. Source numerical data carry attribution; no third-party scripts run. Next: verify Rust, review the generalized positivity/bridge argument and whether meaningful certificate reoptimization is tractable; do not prolong work for negligible numerical changes without a credible route. The prize conjecture beta=1/50 remains far away.

## Fixed-direction reweighting — 2026-11-28 UTC

Budget: 24 nonnegative multipliers (six pointwise terms, eighteen rank-one squares), 107 rows, eleven fixed beta values, at most 10,000 simplex iterations per target. No new SDP directions or third-party execution. Decompose each exact permutation sum into 24 integer basis columns, affine in delta=261-10000*beta. At each target normalize columns by maximum absolute entry and maximize minimum negative margin with nonnegative weights summing to one, using floating-point two-phase simplex. Reconstruct integer weights by rounding 10^20 times the normalized coefficients divided by column scales; verify the resulting inequalities with BigInt, not floating point. The old coefficient vector reproduces the published margin exactly.

| beta | LP normalized margin (approximate) | exact rounded witness |
|---|---:|---|
| .0261 | 3.302e-6 | yes |
| .026099 | 1.750e-6 | yes |
| .026095 | -8.703e-6 | no |
| .02609 | -2.432e-5 | no |
| .02608 | -5.568e-5 | no |
| .02605 | -1.501e-4 | no |
| .026 | -3.080e-4 | no |
| .0258 | -9.420e-4 | no |
| .0255 | -1.896e-3 | no |
| .025 | -3.492e-3 | no |
| .020 | -1.927e-2 | no |

At beta=26099/1000000 (delta=1/100) the rounded nonnegative coefficients are preserved in REWEIGHTED in the Rust test. All 107 integer sums after multiplication by 100 are strictly negative; maximum -17491145487745536. The Rust test checks the original kernel against the basis pointwise and independently checks the new exact certificate. CI pending. Numerical LP failures are not impossibility proofs: no exact dual certificate computed in this pass. The improvement is only 0.000001 from the external bound, and the search provides no credible path to 0.02 with fixed directions. Next derive/verify a rational dual obstruction for the fixed-direction relaxation or inspect a specific stronger inequality; if no such path, document the tiny certificate refinement with generalized positivity/collision reasoning, then close reassessment. Full external proof and novelty still unverified.

## Exact dual obstruction — 2026-11-28 UTC

At beta=5219/200000=0.026095 (delta=1/20), let M be the 107 by 24 matrix of integer permutation-summed basis columns multiplied by 20, so M_ij=20*B_ij+S_ij. The dual search maximizes the minimum column-normalized weighted row sum over nonnegative row weights summing to one. A floating-point LP gave positive margin 0.000008702824562112355; rounded to integer weights at scale 10^12, the 23-row support was verified by exact BigInt arithmetic: all 24 column sums are strictly positive. Exact sums and weights are preserved in the Rust test DUAL. For any nonzero nonnegative coefficient vector x, y^T M x>0, contradicting M x<0 (indeed even M x<=0). Hence no nonnegative reweighting of these six pointwise terms and eighteen fixed rank-one directions can certify this target. This excludes only the fixed basis at this target, not all order-seven certificates, all parameters, or the conjecture. No need to interpret numerical LP failure as proof. Rust CI pending. Next complete the generalized positivity and collision argument for the exact 0.026099 witness, check classification, and write a short research note with credit; no credible large improvement in the fixed-direction regime.

## Generalized proof and classification audit

Manuscript paper/fixed-direction-certificate.tex now supplies the fractional rounding, edge R1 and subset H_t derivations, weighted SOS expectation, and asymptotic collision contradiction directly. No need to import the external finite bridge or its particular B_MAX. Certificate affine scaling is 100 across all terms. Exhaustive classification test covers every 2^21 labeled graph, checks 107 distinct orbits and rejects triangles. Pending CI for classification and manuscript. This is an informal computer-assisted theorem candidate for the tiny 0.026099 bound, not the 0.02 prize target; no graph-level Lean certification or novelty claim.

## Closure — 2026-11-28 UTC

Final Rust verifier job 140822361208, run 46094409002, passed all 44 tests (40 existing and four certificate tests); the exhaustive test compared the union of 107 distinct orbits with all 2^21 labeled graphs. Manuscript workflow 46094408968 completed successfully; fixed-direction-certificate.pdf compiled to three pages, as did the seven other retained manuscript sources. latest unchanged Lean rerun success. Earlier run 46094295993 passed both jobs, but these Lean checks concern prior scalar exchange lemmas, not the new full theorem. The direct proof draft supplies fractional-half rounding, positivity and collision limit; no immediate error found in informal audit. No independent mathematical review, full Lean proof or verified novelty. The candidate coefficient 0.026099 is a tiny improvement on the attributed 0.0261 certificate, not a solution of 0.02. Exact dual witness excludes fixed-direction reweightings at 0.026095. No credible substantive route beyond this basis identified. Repark #128, close the bounded reassessment and stop the authorized queue; further research requires a new actionable trigger or user-directed scope. All artifacts remain in the repository.
