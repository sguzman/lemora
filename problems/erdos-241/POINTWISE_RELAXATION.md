# Pointwise signed-triple relaxation: rigorous limitation

2026-11-28 UTC. This section concerns the continuous relaxation, not the existence of B3 sets. White (2024), https://doi.org/10.4153/S0008439523000565, establishes a unique energy minimizer; Rechnitzer (2026), https://arxiv.org/abs/2602.07292, reports 128 rigorous digits for the unit-interval autoconvolution constant. The primary abstract was checked. The exact numerical interval certificate of the latter was not independently audited. The following rational competitor is independent of that certificate.

Define P=inf over probability measures mu on [0,1] of the smallest L with mu*mu*tilde mu <= L dx (infinite when no bounded density). From signed packing, limsup f(N)/N^(1/3) <= (2/P)^(1/3). Necessarily P>=M: smooth mu by a box of width epsilon to f, then f*f*tilde f has cap L; integrating against f bounds energy by L, whereas support length <=1+epsilon gives energy >=M/(1+epsilon). Let epsilon->0.

## Explicit upper certificate for P

A deterministic coordinate search starting from rounded arcsine bin masses produced the following positive integer weights on 64 equal bins. Search used floating point, but certificate is exact, so the search algorithm is not a proof dependency.

800, 335, 318, 231, 203, 210, 181, 171, 164, 155, 150, 146, 141, 138, 119, 132, 130, 128, 126, 124, 125, 121, 104, 119, 118, 102, 101, 132, 102, 100, 102, 101, 101, 102, 100, 102, 132, 101, 102, 118, 119, 104, 121, 125, 124, 126, 128, 130, 132, 119, 138, 141, 146, 150, 155, 164, 171, 181, 210, 203, 231, 318, 335, 800

Their sum W=10858. Set f(x)=64*w_i/W on [i/64,(i+1)/64), zero outside. Let C=w*w*reverse(w) be the ordinary finite sequence convolution. Translating the reflected density by one unit, the three-fold convolution at x=(j+u)/64, 0<=u<=1, equals

64/(2W³) [C_j u² + C_(j-1)(1+2u-2u²) + C_(j-2)(1-u)²].

Here coefficients outside the sequence are zero; the formula follows by convolving three uniform unit bins (Irwin–Hall quadratic pieces). With a=C_j-2C_(j-1)+C_(j-2), b=2(C_(j-1)-C_(j-2)), d=C_(j-1)+C_(j-2), each quadratic has maximum at an endpoint or, if a<0 and 0<b<-2a, at its interior vertex, with value d-b²/(4a). For each candidate p/q, the strict integer inequality 1000*64*p < 581*2W³*q was checked with BigInt, 400 candidate maxima. Rust reproduces the certificate using i128. The numerical peak is about 0.58096634665, but the exact bound is <0.581.

Thus M<=P<0.581. Even an exact solution of this particular minimax relaxation cannot deliver an upper coefficient below (2/0.581)^(1/3) ~=1.50991079. The possible gain over ~1.515461 is small; the rational density is a competitor for the relaxation, NOT a realizable B3 sequence or a lower bound for the actual B3 extremal constant.

## Compactness criterion for strict gain

P is attained: a minimizing sequence of measures has a weakly convergent subsequence on [0,1], convolution is weakly continuous, and measure domination passes to the limit by nonnegative continuous tests. Likewise define measure energy E(mu)=integral_R |mu_hat(t)|^4 dt with Fourier normalization exp(-2pi i tx). This is weakly lower semicontinuous by Fatou. It has a unique minimizer by strict convexity of |z|^4 and uniqueness of Fourier transforms of measures; equality of transforms almost everywhere implies equality everywhere by continuity. Its minimum is M: smooth any finite-energy measure with a probability box width epsilon and rescale the enlarged support to unit length, which multiplies energy by 1+epsilon and does not otherwise increase it. Conversely densities are measures. Symmetry follows from uniqueness under reflection.

If P=M, a P-minimizer has energy <=P by smoothing and Fatou, hence is the unique energy minimizer and its signed triple convolution is globally dominated by M dx. Conversely if the energy minimizer satisfies that global domination, then P=M. Therefore P>M iff the energy minimizer fails the global pointwise cap. Equality on its support alone is insufficient to settle this; no global cap established here. Even a strict gap would not approach coefficient 1 given the explicit competitor.

## Verification

Corrected signed packing and residue tests passed all three tests in 46099840472. New exact rational Rust test pending; independent BigInt certificate executed successfully with 400 candidates. Novelty unverified. Next investigate stronger combinatorial constraints not implied by continuous pointwise/energy domination, or scalable constructions. The minimax route alone cannot solve #241.

CI 46099956938 passed all four tests, including exact rational peak certificate. BLOCK_PACKING.md develops an independent discrete obstruction to hierarchical constructions.
