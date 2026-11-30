# Singer arc containment and rare-tail obstruction

2026-11-28 UTC. Follow-up to RESEARCH.md. Let S be a cyclic perfect difference set with k>=2 elements and M=k(k-1)+1. Let X_R(t)=|S intersect (t+[0,R))|, t modulo M, 0<=R<=M. Exact moments under uniform t:
E X_R=kR/M, Var X_R=(k-1)R(M-R)/M².
Proof: count point incidences and ordered distinct pair incidences; each distinct ordered offset has exactly one representation as an ordered difference in S. The variance formula follows algebraically.

## Deterministic short-arc deficit bound

Suppose X_R(t0)=x, with deficit delta=kR/M-x>0. For every integer s in [0,R], the s+1 translates of the length R-s arc starting at t0+j, 0<=j<=s, lie inside the original arc, and each contains at most x points. If s<M the starts are distinct. When delta-k*s/M>=0, each contributes at least (delta-k*s/M)^2 to the squared deviation sum. Hence

(s+1)(delta-k*s/M)^2 <= (k-1)(R-s)(M-R+s)/M.

Choose s=floor(delta*M/(3*k)), so 0<=s<=R/3<M, s+1>=delta*M/(3*k), and delta-k*s/M>=2delta/3. This implies

delta³ <= (27/4) * k(k-1)R/M <= (27/4) R.

This is uniform in the translate and in every unit multiplier of S, since any multiplier preserves the perfect difference property. No probabilistic independence or unproved tail approximation. It improves a mere Chebyshev fraction bound to an absolute restriction. The reverse argument using the complementary arc handles an excess via a deficit in its complement, but is not a short-arc excess estimate in terms of R.

## Consequence for trimming larger Singer constructions

Suppose q is a prime power, k=q+1, N=(k-g)^2 with real g=k-sqrt(N)>0, g->infinity and g=o(k). Require N<=M, automatically eventually. Omit an arc of R=M-N=2kg-g²-k+1=(2+o(1))kg residues. The retained size is k-X_R. If the aim is k-X_R>=sqrt(N)-o(g), then X_R<=g+o(g), while its mean is (2+o(1))g. Therefore delta>=(1-o(1))g. The deterministic bound forces

g² <= (27/2+o(1)) k.

In particular if g/sqrt(k)->infinity, no cut or unit multiplier of a Singer perfect difference set of this order can achieve loss o(g) relative to sqrt(N). This obstruction concerns only this trimming construction, not all Sidon sets, not all prime powers, and not the existence of gaps on that scale. The classical BHP exponent 0.525 for prime gaps permits an upper bound larger than sqrt(k); it does not assert such gaps occur. The result neither disproves Erdős #30 nor establishes a new unrestricted lower bound. Related discrepancy and perfect difference-set literature must be audited before any novelty claim.

## Finite diagnostic

Use trace-zero projective classes in F_(p³)*/F_p* for small primes p. A nonzero linear functional has a two-dimensional kernel; projectivizing gives p+1 elements. For any multiplicative ratio outside F_p*, the kernel and its scalar translate are distinct (invariance would force a degree-three minimal polynomial acting in a two-dimensional subspace), hence intersect in a one-dimensional subspace. This proves unique nonidentity projective ratios, i.e. perfect differences. Rust computes finite fields by irreducible cubic, enumerates primitive elements, and takes trace-zero exponents modulo M. Independently verifies all cyclic differences, moments, containment and exact scaled cubic deficit bound for every arc and unit multiplier for p=2,3,5,7. Three supporting scalar Lean lemmas added. CI pending. Next audit upper smoothing/exponent barriers and possible alternatives to perfect-difference trimming. No finite computation asserted as asymptotic evidence.
