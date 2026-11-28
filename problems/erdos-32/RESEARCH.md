# Erdős 32 — eligibility and mathematical frontier audit

2026-11-28 UTC. Pinned Formal Conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file FormalConjectures/ErdosProblems/32.lean, distinguishes:
- erdos_32: existence of A covering all sufficiently large n as p+a, with A(N)=o(log^2 N).
- erdos_32.variants.log_bound: same coverage with A(N)=O(log N).
- log_squared, liminf_gt_one, ruzsa: labeled known results.
The $50 offer reported by Guy E1 is for determining the O(log N) question, not necessarily the weaker little-o question. Source: https://www.erdosproblems.com/forum/thread/32?embed=1 (indexed text; direct page 403), pinned source above. Original reward terms and payout availability not independently verified. Live Left to Solve target URL inaccessible in this session.

## Primary sources and new preprint
Ruzsa, On the additive completion of primes, Acta Arith. 86 (1998), 269–275, https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8638.pdf, pp.269–270 inspected. Erdős' O(log^2 N) construction covers every sufficiently large integer. Theorem 1(a,b) of Ruzsa (and Kolountzakis improvement discussed there) concerns density coverage, NOT eventual coverage. The O(omega(N) log N) result in Theorem 1(b) cannot solve the pinned target without a separate completion argument. Theorem 2 gives liminf A(N)/log N >= exp(gamma) for eventual coverage.

Artyom Radomskii, A lower bound for additive complements to the primes, dated 2026-10-09, https://arxiv.org/abs/2610.14127, Corollary 1 claims A(N) >= c log N log log N for any eventual complement, thereby excluding O(log N). Explicitly leaves little-o(log^2 N) open. Section 4 uses averaging over residue classes, a large-shift covering lemma imported from another 2026 preprint, and a gap in A to ensure divisors are proper. Statement and main argument inspected; imported lemma, its proof and publication status not yet verified. Do not mark solved or rely on the claimed bound without this audit. Not Lemora's result.

## Disposition
Screen #32 as an eligibility/frontier audit before committing substantial research. Next: inspect cited large-shift lemma and proof, check latest status and independent reception, determine whether prize-bearing direction remains available. If claim stands and no prize for weaker target is documented, defer rather than pursue a known result or silently switch goals. The weaker target is mathematically distinct. No lease or submission.

Queue rank 7 (#470(ii)) is deferred for prize priority: Guy B2's reported $10 is for odd weird numbers, not primitive weird infinitude (https://www.erdosproblems.com/history/470 indexed text). Melfi JNT 147 (2015) 508–514 gives conditional infinitude from prime gap hypotheses (https://www.sciencedirect.com/science/article/pii/S0022314X14002637); not an unconditional resolution. Retain research candidate, no separate verified offer; revisit if prize documentation or owner priority changes.
