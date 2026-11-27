# Optimized matching-side selection

2026-11-27. For one of the ten Clebsch parity classes, write each
matching edge's capacities as A_i>=B_i>=0. The minimum cost for
combined selected mass m_i in [0,A_i+B_i] is
A_i max(0,m_i-A_i). If m_i<=A_i take only the larger endpoint.
Otherwise, for any selection x+y=m_i with x<=A_i and y<=B_i<=A_i,
(A_i-x)(A_i-y)>=0 yields xy>=A_i(m_i-A_i). Equality by filling the
larger endpoint and the residual on the smaller.

Hence for a feasible half in this parity class, first take zero-cost
mass up to sum A_i. If more is needed, fill extra capacities B_i in
nondecreasing A_i order. Exchange of extra mass from higher to lower
unsaturated marginal cost proves optimality. This is an exact solution
of the restricted matching-side optimization, not of the full graph.
The Rust arithmetic uses doubled selected mass for odd totals.

Reproduce the same deterministic sparse-weight generator: seed 17,
u32 LCG 1664525*s+1013904223, (s>>8)%n, 16 entries each zero if
rand(2)=1, else rand(100). Exact JS run: 9993/10000 pass the original
uniform-side sufficient condition, 10000/10000 pass optimized side.
The seven uniform failures have (N, independence mass):
(378,165),(470,209),(410,183),(477,206),(462,207),(394,179),(379,180).
All seven satisfy 5 alpha>=2N and hence already fall under Razborov's
Corollary 3.7. Reference https://arxiv.org/abs/2104.09406.
No new mathematical family theorem from this experiment. The pair
formula is elementary; its Lean scalar lemma and independent Rust
regression (including pair brute force) are queued. Need determine
whether every Clebsch weighting outside known sufficient regimes is
covered by optimized matching sides. Next: targeted adversarial search
over alpha<2/5 and higher density, then consider a universal inequality
or counterexamples to this sufficient construction. Prior-art review
did not establish novelty of arbitrary weighted Clebsch theorem.
