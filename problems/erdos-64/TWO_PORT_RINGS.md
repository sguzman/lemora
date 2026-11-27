# A counterexample criterion from two-port rings

2026-11-27. Let H be a finite connected simple graph with distinct
terminals x,y of degree two, every other vertex of degree three,
and no cycle of power-of-two length >=4. Write S for the set of
lengths of simple x-y paths, and A={s+1:s in S}. Since H is
connected, A is nonempty and a=min A>=2, b=max A>=a.

For m>=3 disjoint copies of H, join the y terminal of copy i to the
x terminal of copy i+1 cyclically. The result is finite simple
cubic. Any simple cycle either stays inside one copy, or uses all
m connecting edges: each copy has exactly two boundary edges and
a cycle crosses that cut an even number of times. In the latter
case its length is an element of the m-fold sumset mA, and every
element of mA is realized by independent terminal paths.

Sufficient criterion for a full counterexample: b<2a.
Take a sufficiently large power of two p so p(2a-b)>ab
and floor(p/a)+1>=3. Set m=floor(p/a)+1. Then
p<ma<=p+a and mb<=pb/a+b<2p. Thus all crossing cycle lengths
lie strictly between consecutive powers p and 2p, and all
internal cycles are safe by hypothesis. The resulting cubic
graph would disprove Erdos #64. The actual existence of such H
is unresolved; this is a conditional construction, NOT a solution.

Another sufficient criterion: if every element of A has an odd
common divisor d>1, all crossing lengths are divisible by d and
cannot be powers of two. More generally if d is an odd divisor
of gcd{u-v:u,v in A}, a ring with m divisible by d also forces
all crossing lengths divisible by d, regardless of common residue.
For a power-of-two modulus d, if A lies in a single nonzero
residue modulo d, choose m sufficiently large and not divisible
by d/gcd(a,d). Then ma is nonzero modulo d, and all crossing
lengths exceed d, so none can be a power of two.

These are elementary consequences of exact cut composition.
Targeted literature search on two-pole ring gadgets did not locate
the same criterion; originality remains unestablished. Garcia
arXiv:2609.04686 provides related vertex-replacement calculus.
The previously reported 24-vertex cubic lower bound for avoiding
C4 and C8 is not a bound on all two-port blocks; do not infer it.

Rust finite arithmetic regressions (a<=128) and cycle-lifting
controls on simple paths; these paths are NOT cubic-admissible
gadgets. Lean checks a scalar gap inequality only; full graph
construction and existence of a suitable H are not formalized.
CI pending. Next: exploit the necessary modular and ratio
constraints to screen two-port blocks derived from edge deletions
and structural decomposition; prioritize proof-based exclusions
rather than brute force below known cubic frontier.

Verification update: CI 46080713688 succeeded (18 Rust tests and 13 Lean supporting lemmas). Full graph construction remains informal. See RING_SUMSETS.md for complementary cutoff.
