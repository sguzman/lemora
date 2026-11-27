# Erdős #7 — distinct odd covering systems

Activated 2026-11-27 after parking #647. No lease, submission or award claim.

## Target and awards

Find a finite collection of residue classes a_i mod m_i with pairwise distinct
odd integers m_i>1 whose union is all integers, or prove no such collection exists.

- [Original problem](https://www.erdosproblems.com/7)
- [Lean target](https://lefttosolve.com/p/Erdos7.erdos_7)
- [Formal Conjectures declaration](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/7.lean)
- [Filaseta, Ford and Konyagin historical award source](https://www.ford126.web.illinois.edu/wwwpapers/ffk.pdf):
  Erdős $25 for nonexistence, Selfridge $300 for first explicit example.
  Current availability of the Selfridge award is unconfirmed. Do not count it
  as a guaranteed award or claim the $25 for an existence proof.
- [Erdős Problems history](https://www.erdosproblems.com/history/7)

Default-branch Lean target checked, pinned version still to be confirmed:

```lean
theorem erdos_7 :
    ∃ (C : StrictCoveringSystem ℤ), ∀ i,
      ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤ := by
  sorry
```

Audit equivalence of ideal-theoretic formalization and ordinary residue classes
before claiming a proof. Site difficulty 61/100 (heuristic).

## Literature checkpoint

- Balister et al.: odd squarefree distinct covering systems impossible; earlier
  necessary condition 9 or 15 divides the LCM.
- [Dai et al., arXiv:2611.15110](https://arxiv.org/abs/2611.15110), 11 Nov 2026,
  claims stronger necessary conditions 45 divides LCM and minimum modulus <=9.
  Abstract checked; proof and applicability not yet independently verified.
- [arXiv:2607.25628](https://arxiv.org/abs/2607.25628) reports kernel-checked
  exclusion of LCM <=10000; audit certificate before reusing.
- [Segmented local search](https://arxiv.org/abs/2611.01282) constructs general
  distinct covering systems, not necessarily odd; use as algorithmic inspiration,
  never treat those examples as solutions of #7.
- Existing competing claims of global nonexistence require scrutiny; do not
  assume open status alone proves all claims false.

## First research pass

Build an independent exact finite witness verifier: check oddness, distinctness,
moduli >1, LCM overflow, and all residues modulo LCM. Include a known covering
with even moduli as a negative control for the odd-only property, repeated
modulus covering as another negative control, and a direct periodic-coverage
oracle. Establish density necessary condition sum(1/m_i)>=1 and compare to
available divisor families. Budget: bounded CI, no frontier-scale enumeration.
Then audit recent literature and choose a new targeted approach (SAT/CRT,
structural proof, or construction). No external interaction or paid compute.
