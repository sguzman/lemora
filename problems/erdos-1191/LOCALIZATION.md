# Conditional localization of short differences

2026-11-28 UTC. Follow-up to [residue energy](RESIDUE_ENERGY.md). O'Bryant's preprint https://arxiv.org/abs/2606.28651 establishes the constant used below; abstract checked again. The secondary working report https://www.erdosproblemaday.com/report/1191 suggests multiscale constraints. Full primary proof and novelty comparison remain pending. The following conditional deduction is not an unconditional improvement.

## Statement

Let A be an infinite Sidon set and assume its normalized liminf equals C=2/sqrt(log 2). Each realized positive difference d has a unique smaller endpoint b(d). Fix 0<alpha<beta<infinity and 1<u<v<2. Then, as integer H tends to infinity,

  (1/H) #{d: alpha H<d<=beta H, H^u<=b(d)<H^v}
    -> (beta-alpha) log(v/u)/log 2.

This describes a joint asymptotic law for difference size and logarithmic location. In particular almost all positive differences up to H are realized; the fraction of differences of size comparable to H with smaller endpoint outside [H^(1+delta), H^(2-delta)] is bounded asymptotically by 1-log((2-delta)/(1+delta))/log 2 relative to the size of that band (0<delta<1/2). The outer bound vanishes as delta decreases to zero.

## Proof

Use the preceding note's conditional L² stability for width K=floor(lambda H), any fixed lambda>0. Write n_K(t)=|A intersect (t,t+K]|, f_K=n_K(floor x)/K. On [0,T_K] with T_K=floor(K²/(log K)^4), the L² distance to the function w_K equal to g'(x) beyond a_K=K(log K)^4 and constant g'(a_K) before it tends to zero; g(x)=C sqrt(x/log x). Since norms are bounded, the integral of f_K²-g'² over any interval within [a_K,T_K] tends to zero (Cauchy-Schwarz applied to the difference of squares).

Let L=ceil(H^u), U=ceil(H^v). For either of the integer start intervals J_-=[L,U-K) and J_+=[L-K,U), for large H these lie in [a_K,T_K]. The normalized ordered off-diagonal pair energy on either start interval converges to F=log(v/u)/log 2:

  K^(-2) sum_(t in J) n_K(t)(n_K(t)-1) -> F.

Indeed the integral of g'² is (C²/4) log(v/u)+o(1); endpoints shifted by O(K) do not change this. The diagonal cost divided by K² is at most A(U+K)/K=o(1) by elementary difference counting and v<2.

For a pair with smaller endpoint b and positive difference d<K, the complete number of integer starts containing both endpoints is K-d, namely [b+d-K,b). If b in [L,U) all these starts lie in J_+. Conversely any start in J_- containing the pair forces L<=b<U. Consequently

  sum_(t in J_-) n_K(t)(n_K(t)-1)
  <= 2 sum_(L<=b(d)<U) (K-d)_+
  <= sum_(t in J_+) n_K(t)(n_K(t)-1).

Squeezing gives the limit F for the central expression divided by K².

Define the locally finite positive measure mu_H=H^(-1) sum_(L<=b(d)<U) delta_(d/H). Difference uniqueness gives mu_H([s,t])<=t-s+2/H. Any sequence H->infinity therefore has a vaguely convergent subsequence on [0,infinity), by compactness on bounded intervals and a diagonal argument, with limit dominated by Lebesgue measure. The previous limit gives for every lambda>0

  integral (lambda-s)_+ dmu(s) = (F/2) lambda².

The floor in K changes the continuous test by O(1/H) times bounded local mass. The derivative of the left side is mu([0,lambda]) at every lambda>0 because the limit has no atoms; hence mu([0,lambda])=F lambda. Thus every subsequential limit is F times Lebesgue measure. Interval boundaries have zero limiting mass. This proves the stated law.

To deduce almost all differences up to H are realized, use the law on (alpha,1] with u=1+delta and v=2-delta; let alpha and delta decrease to zero. Uniqueness gives the matching upper bound. The same calculation on (alpha,beta] bounds the fraction outside the stated exponent range.

## Relaxation barrier

The limiting location distribution dx * ds/(s log 2) for scaled difference x>0 and location exponent 1<s<2 is a valid positive measure with Lebesgue marginal in x. All triangular-transform constraints above are satisfied, including simultaneous tests at different fixed width ratios lambda. At the level of individual real-valued differences one can also assign to d>1 a probability distribution for b in [d,d²] by density db/(b log b log 2). It has integral one; for d/H in any compact positive interval the distribution of log b/log H tends to ds/(s log 2) on [1,2]. Thus a model satisfying these marginal constraints exists; no actual Sidon set or consistency of shared endpoints has been constructed. A contradiction requires additional constraints, e.g. consistency of triangles (d1+d2=d3 when endpoints match), or a new construction mechanism. Do not conclude the constant is sharp or that all possible multiscale arguments fail.

## Verification

Finite Rust regressions added for the exact interval squeeze and triangular finite-difference inversion. These check the combinatorial identities, not asymptotic analysis. Previous CI 46101370200 was still in progress when inspected. New CI pending. Next examine shared-endpoint triangle consistency or a stronger multiscale mechanism, then reassess if credible progress remains.
