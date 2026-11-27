# Results — Erdős #7

2026-11-27 — Pass 1, exact finite covering verifier.

Objective: independently validate potential explicit examples and reject invalid
witnesses without false positives. Budget: period at most 1,000,000, at most 1000
classes, one 10-minute CI job. No global enumeration or new exclusion bound.

The union of congruence classes is periodic with period L=lcm(m_i).
Class i covers exactly L/m_i residues modulo L. Thus a cover requires
sum(L/m_i)>=L. This follows from the union cardinality bound, independent of
any independence assumption. The converse is false because classes can overlap.
The Rust verifier uses exact integer density and explicitly marks the union.
A separate direct oracle compares divisibility for each residue, independent of
the marking procedure. It accepts signed residues, rejects non-distinct,
even or trivial moduli, and checks overflow and resource limits.
Outside-budget results are NOT mathematical exclusions. Tests include a valid
distinct covering using even moduli, a repeated-modulus covering, 135 small
odd-class assignments, and a density-sufficient but incomplete family.
No odd distinct covering found or claimed. CI pending.

Next: audit literature and choose a targeted proof or constructive approach.

## Verified pass 1

CI run 46070700814, job 140746688278 completed successfully. All six verifier tests passed. No odd distinct cover found.

## Pass 2

See [fiber screen](FIBER_SCREEN.md). Derived a necessary prime-fiber capacity inequality; exploratory JS benchmark rejects 1,312/1,529 density-passing periods in a conditional sample. Three Rust tests added; CI pending. Not a new frontier result.

Pass 2 CI 46070821893: nine tests passed. Pass 3: [composite fibers](COMPOSITE_FIBERS.md), exploratory 109 survivors; Rust CI pending. Campaign parked; no solution.

Final composite-fiber CI 46070945239, job 140747469674: 12/12 tests passed. Campaign parked, not abandoned.
