# Short-difference energy and residue stability

2026-11-28 UTC. Kevin O'Bryant, arXiv:2606.28651, https://arxiv.org/abs/2606.28651, reports liminf constant 2/sqrt(log 2) for Sidon sets (more generally multiply by sqrt(g) for g-Golomb rulers). Indexed abstract confirmed via https://www.alphaxiv.org/abs/2606.28651; direct arXiv HTML unavailable. The secondary https://erdosproblemaday.com/report/1191 reports v3 and one-scale optimization. Full primary proof still to audit. Below is an independent derivation of the known constant and a residue stability refinement, not a novelty claim.

## Exact finite energy

For a Sidon set A of positive integers, every positive difference occurs at most once: a-b=c-d implies a+d=c+b, and unordered-pair uniqueness forces (a,b)=(c,d) when both differences positive. Fix integers H>=1 and T>=1. For t=0,...,T-1, n(t)=|A intersect (t,t+H]|. Let n_i(t) count members congruent to i modulo r (r>=1). A pair of difference d<H appears in at most H-d windows. Thus
sum_t n(t)(n(t)-1) <= H(H-1),
and
sum_t sum_i n_i(t)(n_i(t)-1) <= 2 sum_{1<=j, rj<H}(H-rj).
The last sum is at most H²/r: the right-endpoint rectangle sum of decreasing nonnegative (H-u) on [0,H], multiplied by 2/r. In particular r sum_{t,i} n_i(t)^2 <= H²+r sum_t n(t). Using sum_i n_i=n,
sum_t n(t)^2 + r sum_{t,i}(n_i(t)-n(t)/r)^2 <= H²+r sum_t n(t).
All statements valid for truncated windows; equality in pair weighting when all starts containing pairs are included. No equidistribution assumption.

## Recovering the known constant

Fix 0<epsilon<1/2. Take a=H^(1+epsilon), T=floor(H^(2-epsilon)). Define f_H(x)=n(floor x)/H for 0<=x<T and B_H(x)=integral_0^x f_H. Then for integer m<=T, B_H(m)= (1/H) sum_{j=1}^H [A(m+j-1)-A(j-1)] >= A(m)-A(H). For real x use m=floor x. Elementary difference counting A(y)(A(y)-1)/2<=y gives A(y)=O(sqrt y). Hence sum_t n(t)<=H A(T+H)=o(H²). Energy ||f_H||²<=1+o(1).

Suppose liminf A(x)sqrt(log x/x)>c'>0. Uniformly for x in [a,T], B_H(x)>=g(x)=c' sqrt(x/log x) for sufficiently large H: choose a strictly larger lower-envelope coefficient, and A(H)=O(sqrt H)=o(sqrt(a/log a)); rounding errors negligible. Put w(x)=g'(a) on [0,a] and g'(x) on [a,T]; g' positive and decreasing for large a (direct differentiation). Integrating by parts against the nonincreasing weight,
integral f_H w >= g(T)g'(T)-integral_a^T g(x)g''(x) dx
= g(a)g'(a)+integral_a^T g'(x)^2 dx.
The first term and a g'(a)^2 are O(1/log a). Since g'(x)^2=(c'^2/4)(1-1/log x)^2/(x log x),
||w||² -> (c'^2/4) log((2-epsilon)/(1+epsilon)) = E.
Cauchy-Schwarz yields liminf ||f_H||²>=E (E>0). Let epsilon decrease to 0 and c' increase to the liminf (or arbitrary c' if infinite): obtain known bound 2/sqrt(log 2).

## Conditional penalty

For fixed r, epsilon and H as above set V_r(H)=r/H² sum_{t,i}(n_i(t)-n(t)/r)^2. Finite inequality gives ||f_H||²+V_r(H)<=1+o(1). Consequently
limsup_H V_r(H) <= 1-(c'^2/4) log((2-epsilon)/(1+epsilon)).
If an infinite Sidon set attains the known upper constant, then on the longer scale window T=floor(H²/(log H)^4), a=H(log H)^4 the same proof applies: A(H)=o(sqrt(a/log a)), sum_t n(t)=o(H²), and log T/log a ->2. At extremal c=2/sqrt(log2), let c' approach c to obtain V_r(H)->0 for every fixed r. Moreover use w with coefficient c itself (linearity in c', inner product lower bounds for all c'<c) to deduce ||f_H-w||²->0 on [0,T]. This is a necessary weighted L² stability condition, not a sufficient condition for an actual Sidon construction. Uniform residue allocation makes penalty zero; cannot get unconditional zero without a new obstruction. No claim that this refinement is absent from literature.

## Verification

New Rust controls enumerate all subsets of [1,12], filter by unique positive differences, compare truncated-window sums with independent pair-weight accounting, check residue penalty for moduli 1..7 and widths 1..15. Three scalar Lean identities/inequalities added; full analytic proof not formalized. CI pending. Next: investigate whether near-extremal scale profiles are mutually incompatible or whether a relaxation satisfies all of them; avoid mistaking a finite test for an asymptotic proof.
