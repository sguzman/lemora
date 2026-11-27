# Exact parametric degree-two optimizer

2026-11-27. Degree-two admissibility is hereditary. Enumerate the 8007
valid full masks M, and for each the vertices i outside M with
M union {i} valid (40688 ordered extensions). For doubled capacities
c_i=2w_i, let U(M)=sum c_i and E(M)=sum edge products in M.
For nonempty M remove its least set bit i, giving P. Then
U(M)=U(P)+c_i; E(M)=E(P)+c_i U(P intersect N(i)).
All accessed submasks are admissible and numerically earlier.
For target N=sum w_i, a feasible endpoint witness has U(M)=N,
or residual r=N-U(M)>0 and admissible extension i with c_i>=r.
Its cost is E(M)+r U(M intersect N(i)). Taking the minimum is
exact for degree-two supports: apply the exchange lemma on an
optimal admissible support, which remains admissible after rounding
other partial masses. Zero-weight full vertices can simply be omitted.
This avoids repeated enumeration of the 322 maximal supports.
Integer arithmetic in Rust is bounded to weights <=1e6 each;
all intermediate values fit u64. No floating-point certificate.

Exploratory deterministic JS, 16 restarts x 200 mass transfers,
seed 512, same LCG as CLEBSCH_ADVERSARIAL.md, positive initial
weights 1..20, up to eight transferred units, accept nondecreasing
objective or random move with probability 3/1000. Total weight
is fixed within each restart, so cost ordering is exact.
All 3200 encountered candidate weights satisfy 50 cost<=4N².
Largest observed ratio 2030/(4*171²)=0.0173557675866, weights
[17,4,15,14,19,20,4,18,13,0,9,8,12,10,0,8].
Prior adversarial example reproduces 1636 doubled-capacity cost.
Rust implements independent recurrence and reproducible search;
CI pending. Finite search is not proof of universality; no
original theorem or prize solution claimed.

Prior-art update: Razborov 2022 (https://arxiv.org/abs/2104.09406)
and the current problem overview
https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0128
were checked again. Overview lists 27/1024 as established and a
2026 claim of 131/5000 with explicit max-cut hypothesis; do not
treat that claim as independently verified. No complete arbitrary
Clebsch weighting theorem established by this search.

Next: focus on proof certificates rather than unbounded random
search. Candidate sufficient condition via averaging compatible
supports or exact symmetry-reduced weight cones; assess complexity
against the remaining prize queue before committing to a long run.
