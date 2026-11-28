# Erdős #30 — finite Sidon-set error term

2026-11-28 UTC. Rank 6, historical listed $1000; current payout eligibility unverified. #1191 final verification passed; #30 now active as the last ranked candidate.

## Exact target

Pinned https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/30.lean inspected. h(N) is maximal cardinality in [1,N] with all unordered sums including repetitions distinct, equivalently unique positive differences. For each epsilon>0 the two-sided error h(N)-sqrt(N) should be O_epsilon(N^epsilon). The pinned source lists the stronger O(1) variant separately. With D(k) minimal diameter, the target is equivalent to D(k)=k²+O_epsilon(k^(1+epsilon)) for every epsilon>0: use h(N)>=k iff D(k)<=N-1, monotonicity and inversion of the two inequalities (rescaling epsilon by a factor of two). Both construction and obstruction directions matter.

## Frontier update

- https://arxiv.org/abs/2610.36207 (Carter, O'Bryant, Tao, submitted 26 October 2026): explicit D(k)>=k²(1/(1+0.945/sqrt(k))-0.945/sqrt(k))-1. Author explanation https://terrytao.wordpress.com/2026/10/28/on-the-diameter-and-distribution-of-sidon-sets/comment-page-1/ gives large-k coefficient 0.94304 for h(N) and mentions a newer certificate. The pinned 2025 coefficient 0.98183 is stale.
- https://teorth.github.io/optimizationproblems/constants/5a.html records 0.9428095 via November 2026 Varlamov exact certificate, prior Hou-Zhao vector-valued smoothing and Akwei claimed method barrier 2sqrt(2)/3. Unrefereed barrier/certificate not independently audited. These are coefficient improvements at exponent 1/4, not prize solutions. Do not spend the campaign merely optimizing this constant.
- https://arxiv.org/abs/2607.01169 (Hou-Zhao); indexed excerpt and tracking page screened. Classical Singer/Bose constructions achieve near sqrt(N) at special lengths; Baker-Harman-Pintz prime gaps give a general lower bound sqrt(N)-O(N^0.2625). See also https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/new-constructions-and-bounds-for-nonabelian-sidon-sets-with-applications-to-turantype-problems/0FC0226A81EE9193799BBD32CE720682 for BHP statement. Full primary proofs and exact current records pending.
- https://www.erdosproblems.com/30 primary page indexed but direct retrieval blocked; sponsor scope not independently confirmed.

## Initial construction screen: cyclic arc moments

Let S be a Singer perfect difference set in Z/M, |S|=k=q+1, M=q²+q+1, so each nonzero ordered difference has multiplicity exactly one. For uniformly random cyclic translate of a fixed consecutive arc of L residues, let X be the count of members of S. Direct double counting gives E X=kL/M, E X(X-1)=L(L-1)/M, and Var X=(k-1)L(M-L)/M², using k(k-1)=M-1. This applies to any L-subset, not just arcs. A translated arc of length N<=M containing X points gives an interval Sidon set of that cardinality by unwrapping; an omitted arc of R=M-N residues loses kR/M points on average, with standard deviation sqrt((k-1)R(M-R)/M²). If k is above sqrt(N) by a prime-power gap g with g=o(k) and g tending to infinity, then R=(2+o(1))kg, mean loss=(2+o(1))g, standard deviation asymptotic sqrt(2g). To obtain sqrt(N)-N^epsilon points for epsilon with N^epsilon=o(g), the best omitted arc must have loss at most (1+o(1))g, a downward fluctuation of order g, rather than typical sqrt(g). Chebyshev only bounds the fraction of such arcs above by O(1/g); it cannot prove their existence or nonexistence. The mean and variance alone do not overcome prime-power gaps. This is a diagnostic, not a new general theorem about optimal Sidon constructions. Affine multipliers preserve the perfect difference set and moments but can change rare tails.

Next: audit upper smoothing limitations and lower construction hypotheses, develop exact Singer arc diagnostic and seek a mechanism for rare sparse arcs or alternatives beyond prime powers. Do not infer asymptotic tails from finite samples. No prize solution, novelty or external submission.

## Deterministic arc containment

[SINGER_ARCS.md](SINGER_ARCS.md): uniform deficit cube bound and restricted large-gap trimming barrier. Exact finite-field/arc tests and scalar Lean pending. Next upper smoothing and alternative mechanisms.

## Scalar smoothing defects

[SMOOTHING.md](SMOOTHING.md): exact weighted convolution identity and barrier for discarding both defects across every nonnegative scalar kernel. Modern boundary/vector methods not excluded. Two finite tests pending. Next stronger defect or cyclic lift mechanism.

## Cyclic slack and interval lifts

[CYCLIC_SLACK.md](CYCLIC_SLACK.md): extended deficit bound to nonperfect cyclic Sidon sets, restricted trimming obstruction under small unused-residue slack, exact collision/hole identity for interval lifts. Two new finite controls pending. No general exponent improvement.

## Collision averaging and consolidation

[COLLISION_AVERAGE.md](COLLISION_AVERAGE.md): macroscopic cyclic collision law and positive-fraction deletion barrier; rare modulus regime unresolved. [Manuscript](paper/trimming-and-smoothing.tex) consolidates restricted construction and scalar barriers. Final CI pending.

## Closure

Final CI 46102170864 passed (8 Rust tests and three supporting scalar Lean lemmas with standard axioms only); manuscript CI 46102170865 passed (3 pages); Bootstrap 46102170866 passed. Parked with [revisit conditions](CLOSURE.md). No unconditional exponent improvement or novelty claim.
