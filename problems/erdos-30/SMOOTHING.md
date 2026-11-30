# Scalar smoothing ceiling and exact defect identity

2026-11-28 UTC. Related literature: Carter–O'Bryant–Tao, https://arxiv.org/abs/2610.36207 (abstract and author exposition https://terrytao.wordpress.com/2026/10/28/on-the-diameter-and-distribution-of-sidon-sets/comment-page-1/ checked); Hou–Zhao https://arxiv.org/abs/2607.01169 (indexed abstract of v3 checked). Tao's tracking page https://teorth.github.io/optimizationproblems/constants/5a.html reports Akwei's vector-valued certificate barrier 2 sqrt(2)/3 and separate three-point relaxation results; these stronger claims have not been independently proof-audited. Below is a self-contained elementary restricted barrier, not a claim to subsume these methods or to be novel.

## Exact nonnegative scalar kernel identity

Let A be Sidon, k=|A|, in [0,N-1]. Let w be a nonzero nonnegative real sequence supported in [0,H-1], H>=1, and set W=sum w, Q=sum w², c(d)=sum_j w(j)w(j+d). Write f=1_A*w on [0,N+H-2], length L=N+H-1. Define missing positive differences B={1,...,H-1} minus the realized positive differences of A. Unique differences imply

sum f² = k Q + 2 sum_(d realized, 1<=d<H) c(d)
       = W²+(k-1)Q - 2 sum_(d in B)c(d).

The identity W²=Q+2 sum_(d>0)c(d) follows by expanding the square. Since sum f=kW, subtract the mean to obtain

k² W²/L + sum_(t=0)^(L-1)(f(t)-kW/L)²
       + 2 sum_(d in B)c(d) = W²+(k-1)Q.

All defect terms are nonnegative. For the uniform window w=1 on [0,H-1] this becomes an exact missing-difference and occupancy-variance identity. It suggests the only route to a stronger bound in this particular argument is quantifying one or both defects, rather than refining the same Cauchy step.

## Barrier for the defect-discarding scalar relaxation

Discard both defects. Every kernel yields k² <= (N+H-1)(1+(k-1)Q/W²). Cauchy-Schwarz gives Q/W²>=1/H, with equality for the uniform kernel; thus the strongest necessary inequality at each support width H is the uniform one. For every real H>0, the right side of that uniform inequality is

(N-1)+(k-1)+H+(N-1)(k-1)/H
 >= (sqrt(N-1)+sqrt(k-1))².

Equality at H=sqrt((N-1)(k-1)) when N,k>1. Integer H cannot produce a smaller right side. In particular, for each fixed 0<c<1, the fictitious cardinality k=floor(sqrt(N)+c N^(1/4)) satisfies k <= sqrt(N-1)+sqrt(k-1) for all sufficiently large N (expand sqrt(k-1)=N^(1/4)+O(1)). It therefore passes every inequality from every nonnegative scalar kernel, even if H and kernel shape vary with N or k. Conversely choosing the nearest positive integer width to the real optimum yields the usual upper bound sqrt(N)+N^(1/4)+O(1); rounding changes the expression H+B/H by O(1) or less for large B. Thus the coefficient 1 and exponent 1/4 are intrinsic to this defect-discarding relaxation, not a lower bound on actual maximal Sidon cardinality.

This does not rule out using boundary information, vector kernels, missing differences, sharper variance inequalities, or arithmetic structure. The modern literature does exploit additional information to reduce the coefficient. No general exponent improvement or prize solution follows.

## Verification and next

Added exact integer tests over all Sidon subsets of [0,9], three nonnegative kernels (including holes), direct convolution, missing differences and centered-variance identities. The preceding Singer CI 46101908976 remained in progress at inspection. New CI pending. Next seek a genuinely new defect estimate rather than repeating the relaxed bound; examine whether cyclic lift/extension can constrain missing differences. If no credible asymptotic mechanism, consolidate and park. Full novelty and primary-proof audit outstanding.
