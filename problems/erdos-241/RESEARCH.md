# Erdős #241 — B3 asymptotic size screening

2026-11-28 UTC. Rank 4, historical $100 listing (https://www.erdosproblems.com/241 and https://www.erdosproblems.com/prizes/100); actual eligibility unverified. Pinned declaration Erdos241.erdos_241 inspected in https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/241.lean. It asks f(N)~N^(1/3), where f(N) is the maximum cardinality of A in [1,N] and every unordered multiset of three elements of A (repetitions allowed) has a distinct sum. Not a restricted-distinct-triple problem. Standard Bose–Chowla gives liminf >=1. A sequence with limsup >1 disproves; upper constant 1 proves in conjunction with known lower bound.

## Frontier audit
- Green, The number of squares and B_h[g] sets, Acta Arith. 100 (2001), 365–390, upper constant (7/2)^(1/3). Need inspect Theorem 17 proof and transfer argument.
- White, An optimal L² autoconvolution inequality, Canad. Math. Bull. 67 (2024), 108–121, DOI https://doi.org/10.4153/S0008439523000565. Nonnegative unit mass on interval length 1; squared autoconvolution lower 0.574636066. Green's reduction gives (2/mu2²)^(1/3), about 1.51546428275. Published abstract checked, section 5 proof not fully audited.
- Andrew Rechnitzer, The first 128 digits of an autoconvolution inequality, 7 Feb 2026, https://arxiv.org/abs/2602.07292. Primary HTML abstract and discussion checked; rigorous high precision bounds advertised, common decimal prefix 0.5746396071515195927... corroborated by OEIS A393459 and author paper. Substituting rounded-down 0.5746396071515195 into existing Green/White inequality gives upper coefficient approximately 1.51546116978632. This is a consequence of known work, not new research; exact interval/certificate and definition match should be checked before claiming a rigorous decimal record. Further generic numerical optimization has negligible room to improve the B3 constant through this same inequality.
- Hisatsuga, Miyazaki, Pohoata, On ill-distributed B3 and B4 sets, 2 Nov 2026, https://arxiv.org/abs/2611.03609. Abstract reports o(N^(1/k)) for k=3,4 when a fixed positive proportion of residue classes omitted modulo every prime in fixed family with divergent reciprocal sum. Full theorem proof not audited. Indicates a structural constraint on dense sets, not unconditional upper constant 1.
- No full solution found in screening; finite exact records do not decide asymptotic.

## Next steps
Read Green Theorem 17 and White transfer explicitly; distinguish known combinatorial energy bounds and loss from generic continuous optimization. Build exact Rust B3 multiset-sum verifier and independently check signed-sum injectivity and finite certificates. Seek B3-specific structure (weighted/conditional energy, residue restrictions, near-equality of packing), or scalable construction beating 1. Avoid merely refining generic autoconvolution constant. Prior #552 modular Sidon work concerns B2 in cyclic groups; do not conflate with interval B3. No external submission, spending, or novelty claim.

## Activation: signed packing

[Signed packing and smoothing](SIGNED_PACKING.md) reconstructs Green's known counting bound and a direct smoothing proof of the existing autoconvolution transfer. Also derives bounded signed-triple density for weak limits. No improved constant. New Rust exact multiset/signed verifier and 4096 subset controls pending. Next test whether pointwise limit constraints or residue-conditioned packing improve the energy argument.

## Residue-conditioned energy

[RESIDUE_ENERGY.md](RESIDUE_ENERGY.md): corrected ordered triple test count after CI failure. For any fixed-modulus residue mass limit p, 2/c³ >= M + (1/2) sum_nontrivial |p_hat|^4. Thus near equality in true Green energy ceiling forces equidistribution in every fixed modulus. No unconditional gain when p is uniform. Corrected test and new residue convolution regression pending. Next pointwise potential/independent packing mechanism.

## Pointwise relaxation limitation

[POINTWISE_RELAXATION.md](POINTWISE_RELAXATION.md): exact 64-bin rational density proves M<=P<0.581, bounding the best possible signed-triple pointwise upper coefficient below by ~1.50991. Compactness/uniqueness reduces strictness to global cap for energy minimizer. Three Rust tests passed; independent BigInt rational check passed 400 candidates, Rust replication pending. No actual B3 construction or improved upper bound. Next investigate B3-specific discrete constraints beyond this continuous relaxation.

## Local block packing

[BLOCK_PACKING.md](BLOCK_PACKING.md): cross-block cancellation yields exact local bound k_i+k_i T-k_i²(k_i-1)/2<=3H-2. For mean occupancy >=1+eta, K³<=6(1+eta)b²H/eta. Thus hierarchical B3 outer index constructions with unbounded b and mean inner occupancy bounded away from one have normalized density tending to zero. Restricted barrier only. Four Rust tests passed; new block filters pending. Next fixed outer block or other constructions, then reassess.

## Translated template lifts

[TRANSLATED_LIFTS.md](TRANSLATED_LIFTS.md): B2 alone forces at most two common labels between any two translated copies in disjoint integer blocks; K<=q+b(b-1) and K²<=q(K+2b(b-1)). No coefficient gain for fixed b over a common Bose–Chowla template with full reserved width; does not cover genuinely different field directions or other encodings. Six Rust tests passed, two more pending. Next alternative algebraic construction screen and consolidation.

## Different affine directions and consolidation

[AFFINE_DIRECTIONS.md](AFFINE_DIRECTIONS.md): distinct normalized affine directions in F_(q³) have disjoint nonidentity ratio sets, hence tagged modular B2 works. Two full q fibers over inner group of order q³-1 cannot satisfy tagged modular B3 by exact local signed packing. Partial fibers and integer carries remain outside this barrier. Eight Rust tests passed, new field regression, three scalar Lean lemmas and manuscript pending. Reassess after verification; no credible global improvement established.

## Closure

Final CI 46100377362 passed (9 Rust tests and three supporting Lean arithmetic lemmas, standard axioms only); manuscript CI 46100377321 passed (3 pages); Bootstrap 46100377383 passed. Parked with explicit [revisit triggers](CLOSURE.md). No unrestricted improvement or novelty claim.
