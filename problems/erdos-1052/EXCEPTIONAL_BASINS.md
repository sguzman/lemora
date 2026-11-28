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
another basin. For the even component q_0=2^a, strictness
gives 2^a<M_0<2^(a+1). Since M_0 is an integer,
v_2(M_0) cannot equal a: that would make M_0=2^a k for an
integer k strictly between 1 and 2. Hence v_2(M_0)≤a-1.
The full product has 2-adic valuation a+1, so the other
basins collectively supply at least two 2-adic units. The
Lean lemmas `basin_two_adic_strict_interval` and
`basin_external_two_adic_supply_two` check this scalar step;
the basin construction and product identity remain informal. The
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
bound. Even the full two-basin scalar relaxation permits
unbounded parameters: for any `a>=1` and `e>=2`, take
`q_0=2^a`, `q_1=3^e`,
`M_0=3*2^(a-1)`, and `M_1=4*3^(e-1)`. Then
`M_0/q_0=3/2`, `M_1/q_1=4/3`, and
`M_0*M_1=2*q_0*q_1`; both basin integers are supported on
the exceptional bases and lie strictly between `q_i` and
`2*q_i`. Thus these necessary scalar constraints do not
bound `a` or `e`. This family is only a solution to the
compressed scalar conditions; no squarefree forests realizing
it are asserted.

## Fixed-parameter theorem audit

The full Subbarao--Warren proof confirms why the existing finiteness
theorems do not close this gap. Theorem 3 (pp. 151--152) fixes the exponent
`m` in `2^m || N`. Its contradiction passes to an infinite sequence
`2^m C D_i` with the same `m`, a fixed factor `C`, and a fixed number of
prime-power factors in `D_i` whose powers increase. The limit
`sigma*(D_i)/D_i -> 1` then contradicts the exact 2-adic valuation. The
argument does not make its bound uniform as `m` varies.

Theorem 4 (p. 152) fixes the number of distinct primes. Its limiting
subsequence yields an odd constant `C` satisfying `sigma*(C)=2C`, which
Theorem 1 rules out. This also gives no bound uniform in the number of
distinct primes. Both theorem scopes match the pinned conjecture's open
parameter.

The basin estimate `2^|F| <= O < 2R`, with `R` dividing the product of
exceptional successors, gives only
`|F| < 1 + sum_{q in E} log_2(q+1)`. This remains dependent on the
exceptional set `E`; it does not bound `a`, `|E|`, or the total number of
components uniformly. Thus these basin constraints plus Theorems 3--4 do
not presently produce a uniform finiteness argument. This is a limitation
of the current route, not evidence that no stronger theorem is possible.

Primary source: [Subbarao--Warren, *Unitary Perfect Numbers*,
Theorems 1, 3 and 4](https://doi.org/10.4153/CMB-1966-018-4), especially
pp. 151--152.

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
still pending. Novelty is unverified. Next: seek a genuinely uniform
constraint on the exceptional set or on the 2-component exponent; the
audited fixed-parameter theorems and current basin inequality do not supply
one. Do not recycle limited experiments as a global solution.

## A 3-power basin in the relaxed family

For the explicit scalar family
`q_0=2^a`, `q_1=3^e`, `M_0=3*2^(a-1)`,
`M_1=4*3^(e-1)` (`a>=1`, `e>=2`), the basin formula for the
3-power root is
`M_1=(3^e+1)*prod_{r in F_1}(r+1)/r`. Exact 2-adic accounting forces
`e=2` and `F_1={5}`: for odd `e`, the root uses all two units of
`v_2(M_1)` and leaves no room for any `r`; for even `e`, exactly one
squarefree prime `r` remains, and cross multiplication gives
`(r-3)(3^(e-1)-1)=4`. Since `r>=5`, only `e=2,r=5` is possible.
The scalar arithmetic is kernel-checked by
`three_basin_no_large_factor` and `three_basin_small_factor` in
`Reductions.lean`; the basin formula and valuation case split remain
informal. This is a restriction on one relaxed family, not a solution.

The remaining even-root condition is
`M_0=(2^a+1)*prod_{s in F_0}(s+1)/s=3*2^(a-1)`. It gives
`sum v_2(s+1)=a-1` and total 3-adic supply exactly one. For odd `a`,
LTE then forces `3∤a`, every `s in F_0` to be `1 mod 3`, and
`2^a+1 ≡ 3 mod 9`; hence `a ≡ 1 mod 6`. For even `a`, exactly one
squarefree component is `2 mod 3`, with `v_3(s+1)=1`; all others
are `1 mod 3`. The known solution 90 is the `a=1` case. For `a>1`,
the exact squarefree closure remains unresolved. See
`THREE_POWER_BASIN.md` for the complete derivation and limits.
