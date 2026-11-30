# Macroscopic cyclic collision averaging

2026-11-28 UTC. Follow-up to CYCLIC_SLACK.md and SMOOTHING.md. This is a self-contained consequence of elementary Sidon equidistribution and weak convergence, not a novelty claim. Modern distribution results are stronger in some settings; full comparison outstanding.

Let A_N subset [0,N-1] be Sidon, with k_N/sqrt(N)->1. Put H=floor(N^(3/4)), f=1_A * 1_[0,H-1], and L=N+H-1. The scalar identity gives sum f²<=H²+(k-1)H. Define a probability density F_N(x)=N f(floor Nx)/(kH) on [0,L/N), zero otherwise. Then integral F_N² <= (N/k²)(1+(k-1)/H)->1 in the limsup. By Cauchy-Schwarz the liminf is at least N/L->1. In fact ||F_N-(N/L)1_[0,L/N)||²=||F_N||²-N/L->0, and hence F_N converges in L² and L¹ to 1_[0,1]. This density is the distribution of (a+j+U)/N for uniform a in A, uniform j in {0,...,H-1} and uniform U in [0,1). The perturbation from a/N is at most H/N->0. The empirical probability measure of a/N therefore converges weakly to Lebesgue probability on [0,1].

Let D_N be the positive difference set. By Sidon uniqueness, nu_N=(1/N) sum_(d in D_N) delta_(d/N) is the positive half of the scaled ordered-pair difference measure, with diagonal excluded. The normalized empirical difference measure converges weakly to the law of the difference of two independent uniforms. The limit has no atom at zero, and k²/N->1, so nu_N converges weakly to (1-x)1_[0,1](x) dx (total mass 1/2).

For M>=N let C_M count residues having ordered difference multiplicity two under cyclic embedding. The identity C_M=|D_N intersect (M-D_N)| gives

(1/N²) sum_(aN<=M<=bN) C_M -> integral_a^b (2-s)^3/6 ds

for any fixed 1<=a<b<=2. Indeed the left side is the mass of [a,b] under nu_N*nu_N, and convolution converges weakly on compact supports. For s in [1,2] the limiting density is the integral from s-1 to 1 of (1-x)(1-s+x) dx=(2-s)^3/6. In particular, for fixed 0<eta<=1, the mean collision count over integer M in [N,(1+eta)N] divided by N tends to [1-(1-eta)^4]/(24 eta)=:m_eta>0. Since C_M<=N, a positive fraction of these moduli have C_M>=m_eta N/2 (e.g. at least m_eta/4 of them eventually). Each such modulus needs deletion of at least C_M/[2(k-1)]=Omega_eta(k) points to make the reduction cyclic Sidon.

## Limits

This is a macroscopic average, not a uniform statement or one about a shrinking modulus interval. It cannot exclude rare moduli admitting efficient cyclic embeddings. The lower-bound construction target requires precisely such fine-scale control; the scalar upper-bound relaxation and restricted cyclic barriers do not give exponent progress. No credible further asymptotic mechanism identified in this pass. Consolidate and park after verification absent a new one. Revisit on a quantitative fine-scale collision estimate that controls exceptional moduli, a direct interval construction beyond prime-power gaps, or a genuinely stronger lower bound on smoothing defects. No claim of prize solution or novelty.

Added finite exact collision-convolution control. Earlier Singer CI 46101908976 passed; three scalar lemmas use standard axioms only. Smoothing verifier passed 5 tests; cyclic and new final checks pending.

Final verification: Final CI 46102170864 passed (8 Rust tests and three supporting scalar Lean lemmas with standard axioms only); manuscript CI 46102170865 passed (3 pages); Bootstrap 46102170866 passed.
