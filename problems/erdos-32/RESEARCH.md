# Erdős 32 — thin additive complements to the primes

Snapshot: 2026-11-27. Parallel research campaign in the Lemora checkout at
`~/Code/Math/lemora`. The lead prize-queue campaign remains
#1052. This #32 campaign targets the main asymptotic question; the advertised
$50 offer concerned a different variant and is not currently a verified
reward for this target.

## Exact pinned target

Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`,
`FormalConjectures/ErdosProblems/32.lean`, defines

```lean
def IsAdditiveComplementToPrimes (A : Set ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ p, p.Prime ∧ ∃ a ∈ A, n = p + a
```

and the open theorem is

```lean
theorem erdos_32 : ∃ A : Set ℕ,
    IsAdditiveComplementToPrimes A ∧
    (fun N => (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) =o[atTop]
      fun N => (Real.log N) ^ 2 := by sorry
```

Thus the target asks for an exact asymptotic additive complement, covering
every sufficiently large integer, with counting function little-o of
`(log N)^2`. Erdős's `O((log N)^2)` construction is already recorded as a
solved variant. The pinned source still marks this main target open.

## Variant and prior-art boundary

Artyom Radomskii, *A lower bound for additive complements to the primes*,
arXiv:2610.14127 (v1 dated 2026-10-09), proves that every exact asymptotic
additive complement satisfies `B(X) ≫ log X log log X`. This rules out the
`O(log X)` variant. The same paper explicitly says the main
`o((log X)^2)` question remains open. The preprint has not been independently
reproved here and peer-review status/award eligibility are not verified.

The historical Guy $50 offer in the pinned declaration is explicitly for
the `O(log N)` variant, now answered negatively by the cited preprint. No
verified reward direction is attached here to the main little-o question.
The campaign is therefore mathematical follow-up, not an award claim.

Kolountzakis, *On the Additive Complements of the Primes and Sets of Similar
Growth*, Acta Arith. 77 (1996), 1–8, proves an **almost** complement result:
all but a density-zero exceptional set are represented, with growth
`O(log x log log x)`. That does not imply every sufficiently large integer
is represented, so it does not settle the pinned theorem. This distinction
is a key mistranslation guardrail.

## First pass: literature and statement audit

**Objective:** determine whether known `O(log x log log x)` or recent lower
bounds already imply the exact pinned target. **Result:** no. Kolountzakis's
exceptional set is density zero, not finite; Radomskii's lower bound is
`Ω(log x log log x)`, which is still `o(log² x)`. The main target remains
open on the evidence checked.

## Bounded proof audit — 2026-11-27

The full 32-page v3 of arXiv:2610.14127 was checked through its large-shift
Lemma 3.1 and block Theorem 1.1. The proof map and equation-level estimates
are recorded in `BLOCK_AUDIT.md`; no contradiction was found in the steps
reviewed, but this is not an independent referee report. The version
explicitly leaves the main `o((log X)^2)` target open.

The `log log X` gain comes from the survivor density `phi(Q)/Q ~ 1/loglog X`
after the primorial sieve, while the large-shift lemma handles only
`O(log X)` forms. The theorem's positive integer block length reaches the
`log X log log X` scale; at `B(X) ~ log^2 X` its prescribed length is below
one, and setting `H=1` leaves about `log^2 X/loglog X` shifts, beyond that
lemma's capacity. This diagnoses the current proof architecture; it is not
an impossibility result.

## Bounded exact-coverage literature pass — 2026-11-27

Completed the focused primary-source pass in `EXACT_COVERAGE_PASS.md`.
Ruzsa's 1998 exact-complement consequence gives only
`liminf B(x)/log x >= e^gamma` under a missing-set condition that exact
coverage satisfies; this is subsumed by Radomskii's existing
`Omega(log x log log x)` result and does not decide the `o(log^2 x)` target.
Kolountzakis's and Ruzsa's thinner constructions concern almost/density-one
coverage and retain exceptional integers. No distinct primary-source
estimate was found that improves the survivor count or bypasses the
large-shift lemma. This is a bounded search result, not a no-go theorem.

Next: check whether any cited theorem controls prime-divisor coverage for
shift sets larger than `O(log X)` while retaining the modulus and translation
range needed by the proof; see the concrete scope in
`EXACT_COVERAGE_PASS.md`.

## Planned scope for the exact-coverage pass

Check primary sources for a distinct consequence of **exact eventual
coverage** that improves the surviving-shift count or bypasses the
large-shift lemma. The goal is a precise additional estimate usable at the
`log^2 X` scale, or a documented reason the reviewed covering approach does
not yield one. Budget: one focused literature pass, no computational search
and no Lean formalization unless a specific novel elementary sublemma
emerges. Do not claim the main conjecture solved from a density-one
complement or finite computation.

## Environment and isolation

The dossier was integrated from a now-removed linked worktree into the original
checkout. The redundant worktree's only `.workspace` file was byte-identical to
the catalog in the original workspace. From the original checkout,
`nix develop --offline --option substitute false -c lemora doctor` resolved the
pinned Formal Conjectures revision and Lean 4.33.1, and the Mathlib smoke check
reported only the standard `propext` axiom. No dependency was downloaded and no
second Lean installation or dependency checkout was created. No lease, external
contact, submission, or paid compute has been used.
