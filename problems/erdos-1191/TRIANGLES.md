# Shared endpoints and triangle consistency

2026-11-28 UTC. Follow-up to [LOCALIZATION.md](LOCALIZATION.md). Conditional on attainment of C=2/sqrt(log 2), derive a lower bound on actual additive triangles with all gaps comparable to H. This excludes an independent endpoint assignment model which satisfies the earlier marginal law in expectation; it does not exclude correlated models or establish an improved unconditional density bound. Literature overlap not audited.

## Necessary triangle abundance

Fix 1<u<v<2. For integer H large, consider t in [ceil(H^u),floor(H^v)), and three integer windows (t,t+H], (t+2H,t+3H], (t+4H,t+5H]. Write their counts N_j(t)=n_H(t+2jH), j=0,1,2. Every choice of one member from each window gives a triangle a<b<c with all three differences in [H,5H], and a in [H^u,H^v+H]. The two adjacent differences are distinct by Sidon uniqueness.

By RESIDUE_ENERGY.md, attainment implies ||f_H-w_H||_2 ->0 with f_H(x)=n_H(floor x)/H and w_H=g' throughout the position interval and its O(H) translates, where g(x)=C sqrt(x/log x). Uniformly there g'(x+2jH)/g'(x)->1. It follows (change variables, triangle inequality, bounded norm of g') that each N_j(floor x)/H differs from g'(x) by o(1) in L² on I=[ceil(H^u),floor(H^v)). Let B be the set where at least one of these three counts is less than Hg'(x)/2. Then integral_B g'(x)^2=o(1), by bounding it by four times the sum of the three squared errors. Thus on G=I minus B, integral_G g'^2 -> log(v/u)/log 2 >0.

The number of pairs (integer start, triangle) equals the integral over I of N_0 N_1 N_2. It is at least H³/8 times integral_G g'^3. Since g' is decreasing and its minimum on I is asymptotic to C/(2 sqrt(v H^v log H)), the latter integral is bounded below by a positive constant (depending on u,v) times H^(-v/2)/sqrt(log H). Each actual triangle is counted for at most H starts (its first point must lie in the first window). Therefore the number of distinct triangles of this kind is

  Omega_(u,v)(H^(2-v/2)/sqrt(log H)).

No pointwise concentration of counts or rate of L² convergence was assumed. This is a necessary condition at C, not an independent upper bound.

## Independent assignment obstruction

For each integer difference d>=2, independently choose an integer b(d) from [d,d²] with probability proportional to 1/(b log b). The normalizing sum tends to log 2 by integral comparison, so uniformly for d in [H,5H] and all integer b, max P(b(d)=b)=O(1/(H log H)). The earlier localization law holds in expectation for this assignment: when d/H lies in a fixed compact positive interval, the distribution of log b(d)/log H converges uniformly to the density 1/(s log 2), 1<s<2. Independence also yields variance O(H) for each count on a fixed difference/position band, giving convergence of normalized counts in probability (and along dyadic H almost surely for each fixed band, by Chebyshev and summability).

For an actual triangle with distinct adjacent differences d,e, the endpoint labels must satisfy b(d)=b(d+e) and b(e)=b(d+e)+d. For d,e,d+e in [H,5H], condition on b(d+e). Independence of the other two distinct labels bounds the probability by O(1/(H² log² H)). There are O(H²) possible ordered gap pairs, so the expected number of such triangles is O(1/log² H). Markov plus the first Borel-Cantelli lemma shows that almost surely along dyadic H there are eventually no such triangles. This is incompatible with the necessary lower bound above, even though the independent model reproduces the marginal localization statistics. No independence is assumed for real Sidon sets; the obstruction specifically rejects this modeling shortcut.

## Verification and next step

Exact finite controls count three-window incidences, bound multiplicity by H and reconstruct the same triangles using the difference-to-endpoint map on all Sidon subsets of [1,10]. Prior Rust verifier jobs succeeded in 46101370200 and 46101446885; exact test counts/logs and Lean still pending at inspection. New tests pending. Next investigate quantitative constraints on correlated endpoint assignments (not random independent assignments); if no asymptotic mechanism, consolidate manuscript and reassess parking. No solution or novelty claim.
