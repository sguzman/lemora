# Local clique bounds at saturation

2026-11-28 UTC. Conditional on C=2/sqrt(log 2), fix 1<u<v<2, integer m>=3, and integer H tending to infinity. Count m-element subsets of A with smallest element in [ceil(H^u),floor(H^v)) and diameter at most D H, for any fixed D>0. The count is o(H^(m/2)). On the other hand, with D=2m-1, and allowing the upper endpoint of the location band to increase by H, the separated-window argument yields at least Omega_(m,u,v)(H^(m-1-(m-2)v/2)/(log H)^((m-2)/2)) such subsets.

## Upper bound

Let K=ceil(D H)+H, L=ceil(H^u), U=floor(H^v). Each subset in the stated band is contained in at least H windows (t,t+K], with integer start t in [L-K,U). Thus H times the count is bounded by sum_t binom(n_K(t),m), and hence by sum_t n_K(t)^m. This incidence estimate uses no Sidon hypothesis. The Sidon property gives n_K(t)(n_K(t)-1)/2<=K-1, so f_K=n_K/K is uniformly O(H^(-1/2)). By saturation stability, on the expanded position band f_K differs in L² by o(1) from g'(x), where g=C sqrt(x/log x). The latter is uniformly o(H^(-1/2)), because u>1. For real nonnegative f,w and integer m>=3, f^m <= 2^(m-1)(w^m+|f-w|^m). Boundedness of the L² norm of w gives integral w^m <= sup(w)^(m-2) integral w²=o(H^(-(m-2)/2)). Similarly integral |f-w|^m<=sup|f-w|^(m-2) integral |f-w|²=o(H^(-(m-2)/2)). Therefore the count is bounded by K^m/H times this o-term, giving the claimed o(H^(m/2)).

## Lower bound

Choose m windows (t+2jH,t+(2j+1)H] for j=0,...,m-1. On the position band, each translated normalized count differs from g' by o(1) in L², and the union of the m bad sets where a count is below Hg'/2 has vanishing g'^2 mass. The good region retains limiting positive g'^2 mass log(v/u)/log 2. Integrating products of counts there gives at least (H/2)^m times integral_good g'^m, which is bounded below by a positive constant times H^m (H^v log H)^(-(m-2)/2). Each subset is counted at most H times. All resulting diameters are at most (2m-1)H and smallest points lie in [L,U+H). This proves the lower bound, generalizing TRIANGLES.md. The upper bound proof is unchanged if U is increased by H.

## Assessment

For fixed v>1, m-1-(m-2)v/2 = m/2-(m-2)(v-1)/2 < m/2. Thus the lower bound is strictly smaller in power than the upper bound. Sending v to 1 after taking limits does not yield a contradiction; the L² stability has no rate that would justify moving v with H. This is an explicit limitation of this clique-counting route, not a theorem excluding every correlated endpoint model. No unrestricted improvement, novelty or prize solution. A quantitative stability estimate or a new structural bound on correlated differences would be required to reopen this route.

Verification: 46101370200 passed (3 Rust tests and 3 supporting scalar Lean lemmas with standard axioms only); localization verifier in 46101446885 passed 5 Rust tests. Triangle CI in progress at inspection. Added finite clique incidence regression and consolidated paper; new CI pending.

Final verification: Final CI 46101633863 passed (7 Rust tests, 3 supporting scalar Lean lemmas with standard axioms only); manuscript CI 46101633860 passed (3 pages); Bootstrap 46101633894 passed.
