# M0 — Literature and elementary reductions

2026-11-28 UTC. Owner confirmed sustained Sun campaign and explicitly authorized switching to Wolfram S-combinator only after exhausting credible Sun leads. No arbitrary pass limit. Exact target remains OeisA308734.conjecture.

## Source audit

Primary preprint arXiv:2202.04057v1, 8 Feb 2022, https://arxiv.org/html/2202.04057v1, retrieved in HTML. Introduction and theorem statements, end of linear sieve section 4 and vector sieve section 6 inspected; not a line-by-line independent validation of the full proof. Published JNT 256 (2024), 253–289, DOI https://doi.org/10.1016/j.jnt.2023.09.004; publisher abstract indexed, full version 403. Do not assume all preprint constants identical to published revision.

- Theorem 1.1: sufficiently large three-square-admissible integers admit a three-square representation with one coordinate a power of 2 times an almost prime with at most 118 prime factors. Ineffective via Siegel class number lower bound.
- Corollaries 1.2 and 1.3: corresponding eventual four-square results, with one smooth coordinate exact and another allowed up to 118 additional prime factors.
- Theorem 1.4: all natural numbers represented by the two restricted coordinates multiplied by additional factors, each zero or with at most 369 prime factors. This is not Sun's target (both extra factors must equal 1, both restricted roots positive).
- Mechanism: for forms x²+y²+d²z² and x²+y²+d3²z²+d4²w², decompose theta series into Eisenstein and cusp parts, use local densities and bounds on cusp coefficients to control sieve counts. In section 4 the sieve level D=m^theta, theta<1/118, and cutoff z=m^gamma, gamma<1/236, cannot eliminate all nonallowed prime factors in a root of size sqrt(m). In section 6 the effective argument chooses D=z^21, z=m^(1/738); its positive count allows 369 prime factors, not complete smoothness. Increasing the cutoff past sqrt(m) without a radically stronger estimate is not justified.
- Sun's OEIS offer USD 2500 for first correct proof confirmed in indexed author text at https://oeis.org/A308734 (2019-07-09). Direct retrieval blocked; no independent payout or continued eligibility confirmation. Prior finite verification claim remains reported, not independently replayed.

Research decision: no direct small adjustment to Banerjee's existing sieve will close the gap. Preserve analytic branch for new sparse-shift estimates; pursue exact arithmetic and algebraic routes in parallel within this single target.

## Elementary reduction

Write A(n) for the exact predicate. If n has a representation, 4n has one by increasing a,c by one and doubling x,y. A(4) follows from four 1² terms. Therefore it suffices to prove A(n) for n>1, 4 not dividing n: recursively remove factors of 4; if the final core equals 1, the original n>1 is a power of 4 and follows from A(4). The converse A(4n) -> A(n) is not assumed, since all roots could be odd when n is odd. Lean local definition matches the pinned predicate syntactically; arithmetic lemmas pending CI, upstream linkage not yet kernel-checked.

## Finite-menu obstruction (elementary CRT)

For any finite set of integer shifts T, no family of representations n=s+x²+y² with s in T covers every sufficiently large n, even among n=1 mod 4. Assign each distinct shift s a different prime p_s congruent 3 mod 4. CRT gives infinitely many n with n=1 mod 4 and n=s+p_s mod p_s² for every s; choose n larger than all shifts. Then each n-s has odd p_s-adic valuation exactly 1, impossible for a sum of two squares (Fermat's criterion, or -1 nonsquare mod p_s). Consequently any fixed finite menu of restricted smooth-root pairs, or any universal bound on all four exponents, fails even after the four-adic reduction. This does not construct a counterexample to the full conjecture, whose shifts can grow with n. It rules out a proof based solely on finitely many fixed shifts. Novelty not asserted. A successful local covering argument must exploit varying exponent choices or a different induction mechanism. Next quantify finite-menu growth and analyze actual congruence constraints with exact oracle.

## M1 initial infrastructure

Rust library enumerates all positive 2,3-smooth and 2,5-smooth roots up to sqrt(n), uses exact two-square factor criterion and witness recovery with explicit operation budget. Independent direct square oracle for small test domain. Budget errors never equal counterexamples. Lean scale and base lemmas, new Nix CI pending. No giant repeated scan.

Follow-up: [LOCAL_ARITHMETIC.md](LOCAL_ARITHMETIC.md) quantifies the finite-menu obstruction and proves individual prime-power coverage. Initial Rust verifier passed; full Lean pending at inspection.
