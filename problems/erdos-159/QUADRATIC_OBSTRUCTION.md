# Uniform obstruction for quadratic planar-function sum graphs

2026-11-28 UTC. Candidate restricted theorem, informal proof; originality unconfirmed. No resolution of Erdős 159.

Let V=F_p^n for an odd prime p, q=p^n. Consider any homogeneous quadratic map Q:V->V (each coordinate is a homogeneous quadratic form), and the simple sum graph on V x V with distinct (x,y),(z,w) adjacent iff y+w=Q(x+z). Affine terms L(x)+c in the map do not change the graph up to isomorphism: subtract L(x)+c/2 from the second coordinate. This includes Dembowski–Ostrom planar polynomials over F_q, since Frobenius powers are F_p-linear; planarity is not needed for the independence lower bound.

## Theorem
There is an absolute b>0 such that every graph of this form has independence number at least b*q^(5/4)=b*N^(5/8), N=q^2. In particular no sequence from this quadratic family can provide the near-square-root independence necessary to disprove #159.

Proof for n>=3: Choose a nonzero F_p-linear functional ell on V. The scalar quadratic form f=ell∘Q has a totally isotropic linear subspace H of dimension h>=floor((n-1)/2). Indeed the radical can be included, and the nondegenerate quotient can be decomposed into hyperbolic planes plus an anisotropic form of dimension at most two. For completeness, diagonalize using odd characteristic. Any nondegenerate ternary diagonal form a*x^2+b*y^2+c*z^2 has a nonzero isotropic vector: set z=1, and intersect the two subsets {a*x^2} and {-c-b*y^2} of F_p, both of size (p+1)/2. In dimension >=3 restrict to three diagonal coordinates. For a nonzero isotropic vector u, nondegeneracy gives v with nonzero polar pairing; replace v by v+t*u to make it isotropic without changing that pairing. The span is a nondegenerate hyperbolic plane; split off its orthogonal complement and iterate. Taking one isotropic line per plane plus the radical gives h>=floor((n-1)/2). For n>=3 this is >=n/4 (minimum ratio at n=4).

Choose T subset F_p^* consisting of exactly one element from each pair {a,-a}. Then T+T excludes 0. Put Y=ell^{-1}(T), of size q*(p-1)/(2p)>=q/3. For any x,z in H, ell(Q(x+z))=0, but ell(y+w) is nonzero for all y,w in Y. Thus H x Y is independent, of size >=q*p^h/3>=q^(5/4)/3.

For n=2, choose any nonzero u in V, and choose a nonzero ell annihilating Q(u) (possible since V has dimension two, even if Q(u)=0). Then H=F_p*u is totally isotropic for ell∘Q. The same construction gives >=q*p/3=q^(3/2)/3.

For n=1, Q(x)=a*x^2. If a=0, all x and y in a fixed choice of representatives of opposite nonzero pairs work. Otherwise scale y by a^{-1}, reducing to the parabola. For sufficiently large p use integers 1<=x<=floor(sqrt(p)/8) and p/4<y<p/2: sums of x have square <=p/16 and sums of y are in (p/2,p), so this rectangle is independent of size >=c*p^(3/2) for an absolute c>0. Smaller odd primes absorbed by decreasing c (alpha>=1). Combining cases proves the uniform claim.

## Scope
The theorem addresses full sum graphs of quadratic maps, not arbitrary induced subgraphs, general Sidon sets, nonquadratic planar maps, or arbitrary C4-free graphs. A family of induced subgraphs might evade this bound; no claim otherwise. It does not establish an exponent for Ramsey numbers or earn a prize. For fixed p and growing n, the subspace construction actually gives order q^(3/2) up to a p-dependent factor. A limited literature search located Wigderson arXiv:2108.08753 and work on dense Sidon sets (https://escholarship.org/content/qt15b1v90m/qt15b1v90m_noSplash_e7126ab19c35d9d31b0717d3bc080da2.pdf, indexed description of planar and DO maps); no direct match for this particular uniform bound located. This is not a full novelty audit.

## Verification plan
Exhaust diagonal scalar quadratic forms over p=3,5, n=3,4 using exact enumeration of nonzero isotropic vectors and (for n=4, required dimension one) a witness line. Also test explicit quadratic vector maps with the ell/H/T independent-grid certificate. This validates arithmetic and implementation only; full theorem remains informal. Prior Rust 7/7 passed; earlier Lean 2/2 checked; latest Lean rerun pending at start of this pass. Next: verify new controls, manuscript with exact restricted scope, assess remaining nonquadratic routes.
