# Signed triple packing and direct smoothing

2026-11-28 UTC. Green's Smith prize essay, https://people.maths.ox.ac.uk/greenbj/papers/smith-prize-essay.pdf, printed p.20, Lemma 18 and Theorem 19, inspected page image; corresponding published result is Theorem 17 according to White §5, https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/an-optimal-l2-autoconvolution-inequality/8D109D51F271CC78EBDA2C99FB35612D. The counting principle is known. The following is a self-contained alternate smoothing derivation of the existing bound, not a new upper constant or a novelty claim.

Let A in [1,N] be a B3 set, k=|A|>=1. For triples with a<=b, c distinct from a,b, the map (a,b,c)->a+b-c is injective: equality gives a+b+c'=a'+b'+c; equality of multisets forces c=c' (otherwise c must be one of a,b, forbidden), then the positive pair is equal. Also no such value belongs to A: a+b=d+c would contradict B2 (implied by B3 via adding a fixed element). The ordered signed triple measure thus decomposes into a good counting measure of multiplicity at most 2 at each integer and an exceptional measure (2k-1)1_A from the cases c=a or c=b. There are k²(k-1)/2 unordered good triples, so k=O(N^(1/3)) from range length <=3N. This is the standard signed counting input.

For integer h>=1 let U_h be the density 1/h on [0,h], and let f=(1/k)sum_{a in A}U_h(x-a). This is a probability density supported in an interval of length <=N+h. Write tilde for reflection. Let K=U_h*U_h*tilde U_h. Then K>=0, mass 1, norm infinity <=1/h, and sum_{z in Z} K(x-z)=1 for every x (almost everywhere suffices): translates of U_h partition unity almost everywhere for integer h, and convolution with the two remaining probability densities preserves the identity. Consequently
(f*f*tilde f)(x) <= 2/k³ + (2k-1)/(k² h).
Indeed the good atoms are bounded by twice the integer lattice counting measure, while the exceptional atoms have mass k(2k-1) before dividing by k³. Integrating against f gives
||f*f||_2² <= 2/k³ + (2k-1)/(k² h).
The autoconvolution inequality with constant M=inf ||g*g||_2² for unit-mass nonnegative densities supported in an interval of length 1 gives the lower bound M/(N+h). Hence
M k³ <= (N+h)[2 + k(2k-1)/h].
Take h=ceil(N^(5/6)), so h=o(N) and k²/h=o(1). This reproduces limsup k/N^(1/3) <= (2/M)^(1/3). White's published lower M and Rechnitzer's more precise numerical work are recorded in RESEARCH.md; no independent 128-digit certificate verification. The argument uses all integer shifts directly, no finite Fourier cutoff.

## Extra weak-limit constraint

For a sequence with k/N^(1/3)->c>0, take a subsequential weak limit mu of uniform probability measures on A/N, supported in [0,1]. The good signed triple atoms on the mesh have masses <=2/k³; exceptional mass (2k-1)/k²->0. Testing against nonnegative continuous compactly supported functions and Riemann sums proves mu*mu*tilde mu <= (2/c³) Lebesgue measure, using weak convergence of product measures. In particular the signed triple distribution has a bounded density. This is a stronger pointwise formulation than a single energy inequality, but may not improve it: one must show a strictly larger lower bound on its density supremum than M, or exploit additional B3 constraints. Do not assume strictness; extremizers of the energy minimization may satisfy a constant-potential condition. Next examine that variational issue and derive local/residue conditional packing constraints.

## Verification
Dependency-free Rust enumerates multiset triples and signed triples with exact collisions. Also verifies exact discrete smoothing energy bound for H=1_A * 1_{0,...,h-1}: H*H*tilde H <= 2h³+k(2k-1)h² pointwise, and sum(H*H)^2 <= kh times that bound. This discrete version uses the same proof (integer-lattice convolution mass h³ and kernel max <=h²), independently checks integer arithmetic rather than approximating continuous integrals. All subsets of [1,12] tested against independent ordered-triple oracle; smoothing checks h=1..5 on valid sets. CI pending.

Correction and follow-up: the unordered good count is k²(k-1)/2, but ordered good count is k(k-1)², not k²(k-1); initial Rust test incorrectly used the latter. CI 46099742338 failed on that assertion. Multiplicity cap and smoothing proof unchanged. See RESIDUE_ENERGY.md for correction and conditional residue refinement.
