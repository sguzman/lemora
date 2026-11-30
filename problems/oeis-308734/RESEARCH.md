# Sun A308734 — sustained campaign foundation

2026-11-28 UTC. Primary selected target. Exact pinned and current-main formal statement inspected, identical blob 8666a70e9ae8be599eb97ccee4405b58f01e21f7. OeisA308734.conjecture states for n : Nat with 1<n, existence of nonnegative a,b,c,d,x,y satisfying n=(2^a 3^b)^2+(2^c 5^d)^2+x^2+y^2. Both restricted squares are strictly positive, unrestricted squares may be zero. No hidden weakening or signed-exponent variant.

## Evidence
- Pinned https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/308734.lean ; current main still marks research open at inspection.
- https://oeis.org/A308734 indexed author July 9 2019 offer USD 2500 for first correct proof; July 30 2022 author report that Jiao-Min Lin verified all 1<n<=1.6e11. Direct OEIS retrieval returned 403, so no independent verification of that range or current payout. Do not simply repeat this finite verification.
- Banerjee, On a conjecture of Sun about sums of restricted squares, JNT 256 (2024), 253–289, https://doi.org/10.1016/j.jnt.2023.09.004 and https://arxiv.org/abs/2202.04057. Abstract reports partial progress on restricted prime factors, ineffective three-square and effective four-square generalizations. Read full theorem statements and hypotheses first.
- https://provetogether.ai/problems/152 Sept 11 2026 pinned open record, not an independent proof. No later full proof identified in targeted search; absence not proof of openness.
- Original Sun references in pinned Lean file; obtain source and prize terms when available.

## Milestone tree (one problem, multiple approaches)

M0 — Exact scope and frontier audit. Read Banerjee full theorem/proof strategy and Sun source; document exact relationship, known results, eligible prize scope and unproved obligations. Do not misinterpret relaxed smoothness or almost-prime results as this conjecture.

M1 — Exact infrastructure. Implement dependency-light Rust certificate generator/independent verification for representations and two-square predicate including zero; exact factorization for large candidate residues with explicit overflow/budget boundaries. Formalize elementary reductions against pinned target in Lean, starting with implication A(n) -> A(4n) by doubling all four roots; since A(4) holds, it suffices to cover n>1 not divisible by 4. This is an elementary reduction, not new mathematics. No repeated full scan through previously verified 1.6e11.

M2 — Arithmetic structure. Use exact Fermat two-square criterion: for each smooth square pair with sum <=n, remaining positive integer represented by two squares iff primes congruent to 3 mod 4 have even valuations; treat zero separately. Study local congruences and finite coverability, identify hard valuation patterns and possible descent beyond powers of 4. Test actual derived constraints rather than generate indiscriminate data.

M3 — Global route competition. A: residue/valuation covering and finite induction if mechanism survives. B: multiplicative transformations or identities (quaternions/four-square representations) that preserve restricted root supports; audit constraints. C: analytic estimates on sums of two squares along smooth-square shifts, starting from existing literature and realistic bounds. These are proposed directions, not established openings to a complete proof. Each branch requires named falsifiable intermediate goals; record exact obstructions and pursue stronger versions where credible.

M4 — Proof and validation. Seek uniform result over all n>1 or a valid effective reduction to an independently verified finite range. No probabilistic heuristic, unverified arithmetic identity, unsupported assumption or finite sample counts as proof. Formalize complete arguments where possible; manuscript, independent checks and novelty assessment. Stop for credible complete prize solution, or when no concrete viable branch remains; do not manufacture further work.

First action on continue: M0 full literature and exact target audit, then M1 elementary descent and exact oracle. No research claim or external submission yet.

## M0 / M1 checkpoint

[Foundation](FOUNDATION.md): preprint theorem and cutoff audit, four-adic descent, finite-menu CRT obstruction. Initial exact Rust oracle and Lean arithmetic pending CI. Next verify and study variable-exponent arithmetic; no automatic rotation.

## M2-A checkpoint

[Local arithmetic](LOCAL_ARITHMETIC.md): quantified exponent growth obstruction, every prime power locally solvable, exact composite-modulus diagnostic. New tests pending. Next common-exponent local theorem; no implication of global integer solvability.

## Simultaneous local lifting

[SIMULTANEOUS_LOCAL.md](SIMULTANEOUS_LOCAL.md): simultaneous composite coverage under explicit repeated-prime exception; principal-unit induction. Not global solvability. Next exceptional prime and exponent cost analysis.

## Third-base refinement

[THIRD_BASE.md](THIRD_BASE.md): free base-2 exponent under explicit 2-adic condition; triple-Wieferich exceptions then suffice, canonical exponent budget, limits of local sieve. Next short-exponent coverage and algebraic transformations.

## Primitive exponents and algebraic branch

[PRIMITIVE_AND_LINEAR.md](PRIMITIVE_AND_LINEAR.md): sharper CRT exponent lower bound on n=7 mod8, short-window order bound, fixed universal linear similarity classification. Next adaptive coordinate and special-subclass transformations. New tests pending.

## Adaptive finite similarity menus

[ADAPTIVE_SIMILARITIES.md](ADAPTIVE_SIMILARITIES.md): finite-menu rational similarity obstruction, fixed-root density bound for inert norm factors, special subclass identities. Next test represented-integer coverage; no universal descent yet.

## Represented-integer obstruction

[REPRESENTED_DENSITY.md](REPRESENTED_DENSITY.md): finite-menu rational similarities fail on a relative-density-one subset of n=7 mod8 even allowing arbitrary initial representations. Uses classical S-unit finiteness and Landau–Ramanujan, not kernel-checked. Next analytic sparse-shift branch.

## M3-C analytic result

[SPARSE_SHIFT_DENSITY.md](SPARSE_SHIFT_DENSITY.md): positive-proportion existence with Omega(log^(3/2) N) distinct shifts on n=7 mod8, using Radomskii's 2025 sieve framework. Novelty not asserted. Next conditioned variance and weighted correlations; no uniform pointwise result.

## Weighted variance

[WEIGHTED_VARIANCE.md](WEIGHTED_VARIANCE.md): exact full-average second-moment limit and nonvanishing conditional variance obstruction; [analytic draft](paper/sparse-shifts.tex). Next periodic approximation and positivity.

## Periodic approximation

[PERIODIC_APPROXIMATION.md](PERIODIC_APPROXIMATION.md): exact averaged kernel match, L² martingale limit, reduction of density-one existence to positivity almost everywhere. No positivity claim. Next lower-tail estimates.

## Quantitative periodic tail and cylinder coverage

[CYLINDER_COVERAGE.md](CYLINDER_COVERAGE.md): Fourier tail bound, positive density in compatible arithmetic cylinders, explicit lower-tail criterion. Next prime-by-prime local density analysis; positivity a.e. still open.

## Prime-relative martingale

[POSTERIOR_COLLISIONS.md](POSTERIOR_COLLISIONS.md): exact good-prime relative update, conditional collision variance, sufficient summability criterion. Next posterior anti-concentration and bad-prime control; no density-one claim.

## Polynomial-collapse alternative

[POLYNOMIAL_COLLAPSE.md](POLYNOMIAL_COLLAPSE.md): all-prime variance bound, second-likelihood martingale, posterior distortion and order estimates. Positivity reduced to excluding finite zero updates and polynomial subsequential collapse.

## Conditional density one

[CONDITIONAL_DENSITY_ONE.md](CONDITIONAL_DENSITY_ONE.md): conditional tail, quiet prime-size interval argument and super-polynomial extinction barrier. Reciprocal summability of exceptional inert primes suffices on finite-survival paths; absence gives density one on 7 mod8. Hypotheses unproved. Next exceptional-prime bypass and literature audit.

## Three-exponent extension

[THREE_EXPONENT_DENSITY.md](THREE_EXPONENT_DENSITY.md): extension to five primitive residue classes, triple-Wieferich condition and full-domain conditional density bounds. Published finite exceptional-prime search audited, no infinite theorem found. Next hard-class comparison and pointwise gap.

## Isolated order factors

[ISOLATED_ORDER_FACTORS.md](ISOLATED_ORDER_FACTORS.md): posterior affine-line atom bound bypasses Wieferich exceptions at primes with isolated order factors, including safe primes. Next non-isolated factor distortion and pointwise gap.

## Non-isolated order factors

[NONISOLATED_ORDER_FACTORS.md](NONISOLATED_ORDER_FACTORS.md): deletion and bounded split-prime distortion broaden the exceptional-prime bypass. Remaining general distribution and pointwise proof gaps are explicit.

## Pointwise character sum

[POINTWISE_CHARACTER_SUM.md](POINTWISE_CHARACTER_SUM.md): exact uniform common-cutoff character identity with bounded error and small-modulus orbit approximation. The signed tail remains uncontrolled. Lean elementary reductions extended, CI pending.

## Greedy CRT exponent barrier

[GREEDY_CRT_BARRIER.md](GREEDY_CRT_BARRIER.md): stronger necessary exponent growth on a sequence via greedy inert-prime covering. Not a pointwise existence proof. Lean syntax corrected; CI pending.

## Pointwise parity sieve

[POINTWISE_PARITY_SIEVE.md](POINTWISE_PARITY_SIEVE.md): uniform small-prime survivor count using fresh primary exponent components. Finite cutoff hypotheses and large-prime obstruction explicit; no pointwise existence proof.

## Large-prime separation

[LARGE_PRIME_SEPARATION.md](LARGE_PRIME_SEPARATION.md): uniform graph independent-set bound and exact private-prime witness. Nine supporting Lean declarations verified; pointwise existence remains open.

## Near-square barriers

[NEAR_SQUARE_BARRIERS.md](NEAR_SQUARE_BARRIERS.md): adaptive greedy near-square density obstruction, exact finite witness and polynomial fixed-norm-change classification. Variable rational identities remain open.

## Rational descent barriers

[RATIONAL_DESCENT_BARRIERS.md](RATIONAL_DESCENT_BARRIERS.md): universal rational integrality reduces to polynomiality; fixed norm changes reduce to linear similarities. Exact denominator checks and remaining adaptive/variable multiplier limitations. Next exhaustion review.

## Campaign closure

[CLOSURE.md](CLOSURE.md) records the sustained review, verified supporting results and explicit reopening conditions. Parked; not disproved.
