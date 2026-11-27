# Inverse last-prime-power constraint for fixed excess

2026-11-27. Consider positive A,B,C in A*sigma(t)-B*t=C.
For t=u*p^e, e>=1, prime p coprime to u, set S=sigma(u),
v=p^e, Z=1+p+...+p^e. Multiplicativity gives A*S*Z=B*u*v+C.
Reduce mod p: Z=1 mod p, v=0 mod p, so p divides A*S-C.
Unless that difference is zero, candidate final primes are exactly
a subset of its finitely many prime divisors. Factor that one
integer rather than scanning prime intervals. For each candidate:
  (A*S*p-B*u*(p-1))*v=A*S+C*(p-1).
This follows by multiplying the original identity by p-1.
The coefficient must be positive; its quotient into the positive
right side must be an exact power p^e with e>=1. The exponent is
therefore unique. Conversely these checks with p coprime to u
give the equation (cancel p-1); no separate abundance assumption
is needed when A,B,C encode the fixed core.
For A*S=C the modular factor filter degenerates; no completeness
claim for that branch.

For the excess-630 route A=32656, B=32865, C=105,
A*S>C always. In particular any remaining prime >630 can be
found by factoring 32656*S-105, and no unbounded exponent loop
is needed. Further exact congruences:
  313*t+1=32656*(sigma(t)/105);
  t=7 mod 16, t=12 mod 13, t=1 mod 157.
For any prime p|t, p>630, p does not divide sigma(t), since
otherwise p divides 105; hence p never divides any constituent
prime-power divisor sum. Also 313 does not divide sigma(t),
since 32656 is coprime to 313 and 105 is nonzero mod 313.
This can prune cross-divisibility, including odd exponents
at p=-1 mod 313. These elementary constraints are not a global
nonexistence proof.

Prior-art comparison: ProofAtlas current page
https://www.proofatlas.ai/collaboration/odd-weird-numbers/
reports at least seven squarefree bases / at least five bases with
arbitrary exponents for this specific route; no claim to improve
those bounds. General last-prime inversion resembles classical
fixed-abundance factor searches. Novelty unconfirmed.
No new actual candidate multiplier. Rust tests synthetic equations
with u<=50, primes<=13 and exponents<=4; exact factorization cap
100,000 iterations, degenerate or exhausted search returns None.
Known even weird 70 is a control. Two supporting Lean lemmas
check algebra and residue constraints, not divisor-sum multiplicativity.
Previous prime-extension CI 46082797236 passed both jobs;
two-prime Rust suite passed 8 tests (CI 46083009045).
New CI pending. Next: seek meaningful finite bounds for a fixed
number of bases or a genuinely distinct core construction; do not
mistake modular pruning for resolution.

Follow-up: FINITE_BASES.md gives a terminating search tree at fixed base count, including unbounded exponents. No practical runtime claim.
