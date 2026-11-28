# Compressed exceptional basins

2026-11-28 UTC. Using SQUAREFREE_FOREST.md, partition the
components into basins, one per exceptional component q_i
(the even component or an odd prime power of exponent >=2).
Each squarefree odd component belongs to the basin of its
unique exceptional ancestor. In basin i let F_i be the
squarefree vertices and define
 M_i=(q_i+1)*product_{r in F_i}(r+1)/product_{r in F_i}r.
Each squarefree r has precisely one incoming unit valuation
from inside its basin, so all denominators cancel exactly,
and M_i is a positive integer supported only on exceptional
bases. The product of the M_i equals twice the product of
the exceptional q_i. For two or more exceptional components
each basin is a proper subset, so
 q_i < M_i < 2*q_i.
Thus q_i does not divide M_i. In particular its own prime
valuation in M_i is at most e_i-1. Every odd exceptional
base requires at least one incoming unit valuation from
another basin. For the even component q_0=2^a, the strict
bound M_0<2q_0=2^(a+1) gives v_2(M_0)≤a, while the full
product has 2-adic valuation a+1. Thus the other basins
collectively supply at least one 2-adic valuation. The
compressed directed graph,
ignoring self loops, remains strongly connected by the
original cut result. With one exceptional component the
strict upper bound is replaced by equality M_0=2*q_0.

In the two-exception case q_0=2^a, q_1=p^e, the smooth
integers must be
 M_0=2^u*p^v, M_1=2^(a+1-u)*p^(e-v),
where u<a and 1<=v<=e. Therefore
 2^(a-u)<p^v<2^(a+1-u).
This is a relative interval constraint, not an absolute
bound. The squarefree forest can be reconstructed, but no
argument here bounds a, e, p or the number of exceptional
bases. The elementary smoothness/valuation requirements
alone allow arbitrarily large parameters; the actual
basin construction still must be imposed.

Rust regression checks compressed product, support, and
strict intervals on five known UPNs. Prior reconstruction
CI passed 17 Rust tests (46085608472); a fresh local
Nix-pinned run passed all 18 tests in the current tree.
The local Lean compile also passed after adding scalar
lemmas that formalize the 2-adic deduction above. Its
axiom report contains only `propext`, `Quot.sound`, and
`Classical.choice`; the basin construction and product
identity are not formalized. No new CI run or global bound
is claimed. The accompanying LaTeX draft now records this
milestone and the corrected supply count; compilation is
still pending. Novelty is unverified. Next: audit the
fixed-exponent and fixed-component proofs against the
primary literature, then determine whether either admits
a uniform strengthening. Do not recycle limited
experiments as a global solution.
