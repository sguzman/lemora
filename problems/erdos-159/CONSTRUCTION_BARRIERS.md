# Construction route: planar sum graphs and spectral barrier

2026-11-28 UTC. No new Ramsey lower bound or solution.

## Verified finite controls
Run 46092351413 verifier job 140815929649 passed all seven tests. Exact include/exclude search on orthogonal polarity graphs (loopless):
| q | vertices | independence number | search nodes |
|---|---:|---:|---:|
| 2 | 7 | 3 | 9 |
| 3 | 13 | 5 | 23 |
| 5 | 31 | 10 | 235 |
The earlier 46092118171 run completed both jobs successfully; 46092241619 and 46092351413 Lean jobs last observed pending. The two original supporting Lean lemmas were already checked and audited. The small graph controls do not support an asymptotic exponent claim.

## Prior art and failed construction
- Bohman–Keevash, The early evolution of the H-free process, Invent. Math. 181 (2010), 291–336, https://www.math.cmu.edu/~tbohman/papers/inv10.pdf (indexed excerpt, not full proof inspected): cycle-free process gives known lower-bound direction.
- Mubayi–Verstraete, A note on pseudorandom Ramsey graphs, JEMS 26 (2024), 153–161, https://ems.press/journals/jems/articles/11088143 and https://arxiv.org/abs/1909.01461: polarity graph transference matches the C4-free process bound, not a new exponent.
- Wigderson, Paley-like graphs for the Ramsey number r(C4,K_t), https://arxiv.org/abs/2108.08753 (corrected full short text inspected): the original proposed near-square-root independence of the parabola graph was false. Tait's independent grid gives Omega(p^(3/2)) on p^2 vertices; spectral upper bound matches it. Do not recycle the disproved conjecture. For x,z in (0,sqrt(p)/4), (x+z)^2<p/4, while y,w in (p/4,p/2) have y+w>p/2 and <p; thus no edge, and the grid has order p^(3/2). This reproduces the cited argument, not Lemora novelty.

## General planar-function sum graph
Let q be an odd prime power, F=GF(q). Let f:F->F satisfy that for each nonzero a, x->f(x+a)-f(x) is bijective. Construct graph on F^2, with distinct (x,y),(z,w) adjacent when y+w=f(x+z). Temporarily allow loops and denote its symmetric adjacency matrix by M.

Every row sums to q (one second coordinate for each first coordinate). Two vertices with identical first coordinate and different second coordinates have no common neighbor. With different first coordinates the common-neighbor equation f(x+t)-f(z+t)=y-w has exactly one solution t, by the hypothesis. Thus the looped graph matrix satisfies exactly
  M^2=q I+J-B,
where J is the all-ones matrix and B is block diagonal with q all-ones q-by-q blocks (one block per first coordinate). In particular deletion of loops leaves a C4-free graph. The constant direction of M has eigenvalue q; on its orthogonal complement M^2 has eigenvalues 0 and q, by the block decomposition, so the absolute eigenvalues there are at most sqrt(q).

For an independent set S of the loopless graph with size s, its indicator has M-quadratic form at most s (only loops can remain). Decomposing into the constant direction and its orthogonal complement gives
  s >= s^2/q - sqrt(q)*(s-s^2/q^2) >= s^2/q - sqrt(q)*s.
Hence s<=q*(sqrt(q)+1). This is an elementary spectral bound of order N^(3/4), not the N^(1/2+o(1)) required to disprove Erdős 159. It does not prove no planar function can improve on the parabola: the spectral upper bound is a certificate ceiling of this argument, not a universal lower bound on independence.

## Quadratic equivalence and limited grid obstruction
For f(t)=a*t^2+b*t+c with a nonzero, the bijection (x,y)->(x,(y-b*x-c/2)/a) sends the graph to the parabola graph. Thus varying these coefficients does not evade Tait's obstruction (for prime fields as in his result).
For a fixed integer polynomial f of degree D>=1 with coefficients independent of p, consider the prime-field graph. There is a fixed small C>0 such that for all sufficiently large p and integers 1<=x,z<=C*p^(1/D), |f(x+z)|<=p/8. Residues of f(x+z) then lie in [0,p/8] or [7p/8,p). Choose y,w in (p/4,3p/8), giving y+w in (p/2,3p/4), disjoint from those residues. This yields an independent grid of order p^(1+1/D)=N^(1/2+1/(2D)). If f also meets the planar condition, the graph is C4-free; the grid itself needs no such condition. In particular no single fixed bounded-degree integer polynomial construction of this form disproves the conjecture. This says nothing about varying polynomials, degree tending to infinity, extension field functions, other Sidon sets, or the universality question. Originality of this simple extension is not established.

## Disposition and next step
The standard random process and transference reach the existing frontier; neither yields a near-square-root construction. The quadratic proposal is known to fail. The more general planar-function question remains mathematically open in this dossier, with no credible construction yet. Next investigate whether a non-quadratic family or a structural upper-bound route can evade the fixed-degree and spectral barriers, then consolidate the multiplicity-exchange results and negative routes in a LaTeX manuscript. Avoid new finite sweeps without a distinct falsifiable objective. No external submission.
