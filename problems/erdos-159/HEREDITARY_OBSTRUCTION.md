# Hereditary quadratic obstruction and remaining nonquadratic route

2026-11-28 UTC. Candidate informal extension, not a complete solution or a novelty claim.

## Induced subgraphs of quadratic planar sum graphs

Let V=F_p^n, p odd, n>=3, q=p^n, Q:V->V a homogeneous quadratic planar map. Its sum graph has adjacency y+w=Q(x+z) for distinct vertices. Remove affine terms by the isomorphism in QUADRATIC_OBSTRUCTION.md. Change coordinates t=y-2Q(x). The exact edge identity becomes
    t+s=-Q(x-z).
This follows from Q(x+z)+Q(x-z)=2Q(x)+2Q(z). The absolute-point set t=0 is independent: for u!=0, Q(u)=0 would give the same value of the bijective difference Q(v+u)-Q(v) at v=0 and v=-u (both zero). Thus Q(u)!=0.

Let U be any subset of M vertices. If at least M/2 have t=0 they already give an independent set. Otherwise choose a nonzero linear functional ell:V->F_p uniformly, and a set T of one representative per nonzero opposite pair (fixed independently of ell). For each nonzero t, ell(t) belongs to T with probability
    ((p-1)/2)*p^(n-1)/(q-1) >= 1/3.
Therefore some ell retains at least M/6 vertices with ell(t) in T. For this ell, choose a totally isotropic subspace H for ell∘Q of dimension h>=floor((n-1)/2)>=n/4, as proved in QUADRATIC_OBSTRUCTION.md. Partition the retained vertices by the cosets of H containing their first coordinates. Within a coset x-z belongs to H, so ell(-Q(x-z))=0, while ell(t+s) cannot be zero. Every part is independent. There are q/p^h cosets, so
    alpha(G[U]) >= M*p^floor((n-1)/2)/(6*q) >= M/(6*q^(3/4)).
The absolute-point case also satisfies this bound.

Consequently if M>=q^(3/2+epsilon) for fixed 0<epsilon<=1/2, then alpha>=M^(1/2+epsilon/4)/6: M^(1/2)/q^(3/4)>=q^(epsilon/2)>=M^(epsilon/4) since M<=q^2. For fixed p and n growing, the sharper first bound is at least M/(6*p*sqrt(q)), so the same argument gives a power saving for M>=q^(1+epsilon), with a p-dependent constant. This covers sufficiently dense induced subgraphs, NOT all induced subgraphs or all C4-free graphs. Planarity is required here for the absolute-point argument (unlike the previous full-graph theorem). No claim that these exponents are optimal.

## Nonquadratic literature and restricted subfield obstruction

Andreoli, Budaghyan, Coulter, Haukenes, Kaleyski and Piccione, On a classification of planar functions in characteristic three, Cryptography and Communications 17 (2025), 823–853, DOI 10.1007/s12095-025-00781-y, section 3 list item CM (https://link.springer.com/article/10.1007/s12095-025-00781-y): the known non-DO examples at publication were the Coulter–Matthews monomials x^((3^i+1)/2) over F_(3^n), i odd and gcd(i,n)=1. The survey states EA and CCZ equivalence coincide for planar functions. This is a survey of known classes, not a proof all planar maps are quadratic or CM. For an EA change F(x)=B g(Ax+a)+Lx+c (invertible additive A,B, additive L), the sum graph isomorphism is (x,y)->(Ax+a/2,B^(-1)(y-Lx-c/2)); hence these transformations do not change full or induced independence numbers.

If a monomial f on F_q has a proper subfield K of size q^(1/d), d>=2, then f(K) subset K (including zero for positive exponents). Select a nonzero F_p-linear functional ell vanishing on K, and opposite-pair representatives T in F_p^*. The rectangle K x ell^(-1)(T) is independent, with size >=q^(1+1/d)/3. Thus CM families over extensions of bounded composite index cannot disprove #159 by full sum graphs. This does not cover unbounded index or prime extension degrees, and no uniform nonquadratic obstruction is obtained. The remaining CM case requires genuinely new structure, not merely the quadratic isotropic argument. No separate literature novelty claim.

## Next
Verify the outstanding five-lemma and manuscript CI. Incorporate this extension into the manuscript with full scope caveats; investigate CM prime-degree route if credible, otherwise campaign review. No new experiment in this documentation-only step. No external submission.


## Polynomial-basis obstruction for bounded exponents (2026-11-28 UTC)

Let p be fixed and odd, F=F_(p^n), n>=2. For a positive integer D and a monomial f(x)=a*x^D, choose a primitive field generator theta, with 1,theta,...,theta^(n-1) a basis over F_p. Set h=floor((n-2)/D)+1 and H=span(1,theta,...,theta^(h-1)). Then H+H=H and for x in H, x^D is represented by a polynomial in theta of degree at most D(h-1)<=n-2. Thus f(H) lies in a proper F_p-linear subspace even when a varies (a=0 is trivial). A nonzero ell annihilating that subspace and a choice T of opposite-pair representatives give an independent rectangle H x ell^(-1)(T), of size >=q*p^h/3 >= q^(1+1/D)/(3*p^(1/D)). Here h>= (n-1)/D follows by integer division. No planarity required.

For CM monomials D=(3^i+1)/2, each fixed i thus admits a uniform power saving in the independence lower bound as n varies, including prime n. A bounded set of i has a common positive exponent saving. This does not resolve families with i and n growing jointly, for which D is unbounded. The proof depends on fixed p for its constant; in the CM application p=3.

More generally remove the constant term from a polynomial of ordinary degree D (an affine shift in the second coordinate). Write A=D(D+1)/2. For n>D choose h=floor((n-1-D)/A)+1. For f(x)=sum_{j=1}^D a_j*x^j, the span of f(H) lies in the sum of a_j times the subspace of theta-polynomials of degree <=j(h-1). Its dimension is at most D+A(h-1)<=n-1; use the same rectangle. This gives size >=q*p^h/3, which for fixed p,D is Omega_(p,D)(q^(1+1/A)) as n grows. Coefficients may vary with n. This is an elementary bounded ordinary degree obstruction, not a statement about bounded algebraic degree over the prime field, which is different.

## Remaining obstacle and disposition

The two usable CM reductions (bounded exponent and subfields of bounded index) are not exhaustive. E.g. prime n and growing odd i coprime to n satisfy neither. The scalar quadratic isotropic argument does not extend merely from f being planar or even. The spectral certificate gives an upper bound of order q^(3/2), not the near-q upper bound needed for a disproof. No credible new route to a universal exponent improvement or a near-square-root construction identified in this screening. Consolidate and verify manuscript; assess parking rather than run redundant finite sweeps. Novelty is unconfirmed and the full Erdős conjecture remains unresolved.

## Prior-art correction — 2026-11-28 UTC

Tait and Timmons, Independent sets in polarity graphs, SIAM J. Discrete Math. 30 (2016), DOI 10.1137/16M1057656, https://arxiv.org/abs/1601.05058, Theorem 1.1 and proof (preprint pp.3,5) inspected directly. Their affine adjacency is the same sum graph; their quadratic-extension subfield rectangle uses opposite-pair representatives and is the same mechanism, with stronger constant in that case. Credit is required; bounded-index extension is elementary. Their conjecture for general polarity graphs provides relevant context. No novelty claim for any of our restricted variants.
