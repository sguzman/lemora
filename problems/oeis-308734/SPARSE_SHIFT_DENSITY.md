# M3-C — Positive-proportion sparse-shift theorem on 7 modulo 8

2026-11-28 UTC. Literature-guided partial result, not a proof of Sun's conjecture or a novelty claim. The proof adapts the Romanoff-type moment argument of A. Radomskii, arXiv:2504.09954v1 (14 Apr 2025), https://arxiv.org/html/2504.09954v1 , especially Example 2, Lemma 2.1 and its proof of Theorem 1.1. Full HTML inspected. The published/primary underlying sieve proof in Friedlander–Iwaniec not independently replayed. Related September 2026 preprint https://arxiv.org/abs/2609.38207 concerns products of powers; only abstract accessible, not asserted to cover this additive two-dimensional shift family.

## Theorem (draft)
For all sufficiently large N there are at least c N distinct n<=N with n=7 mod8, each having at least c' (log N)^(3/2) distinct pairs (b,d) of nonnegative integers such that

n = 9^b + 25^d + x² + y²,

with x,y nonnegative integers. Constants c,c'>0 are absolute. In fact one may insist that x²+y² is odd and the two free roots coprime. These are exact Sun representations with a=c=0. The result is only positive proportion, not density one or all n.

## Collision-free box
For sufficiently large N take b in the integer interval [ceil(log N/(3 log 9)), floor(log N/(2 log 9))], d in [0,floor(log N/(6 log 25))]. Denote their lengths L_b,L_d, both asymptotic to positive multiples of log N. Put B={9^b+25^d}. All shifts are at most sqrt(N)+N^(1/6)<=N/2, all are 2 mod8. They are distinct: if b differs, the difference between the powers of 9 is at least 8 N^(1/3), larger than any difference between the powers of 25. If b is equal, d must be equal. Thus K=|B|=L_b L_d is of order (log N)^2.

## First moment
Let A be the positive integers composed entirely of primes 1 mod4 (including 1). These are precisely the odd positive integers representable by two coprime squares, by the classical Gaussian-integer criterion. Radomskii Example 2 gives |A cap [1,X]| asymptotic to a positive constant times X/sqrt(log X); we use only the order, not its printed constant. Let A_5 be its subset 5 mod8. All A members are 1 or 5 mod8. Multiplication by 5 maps the 1 mod8 members <=X/5 injectively to A_5 <=X. The 5 mod8 members <=X/5 already belong to A_5 <=X. Taking the larger of these two sets yields |A_5 cap [1,X]| >= |A cap [1,X/5]|/2, hence is of order X/sqrt(log X). No disjointness of those images is needed.

For n<=N define R(n)=sum_{s in B} 1_{A_5}(n-s), extending the indicator by zero for nonpositive inputs. Every nonzero term has n=7 mod8. Since s<=N/2, every A_5 member <=N/2 contributes for every s. Therefore sum R(n) >> K N/sqrt(log N).

## Uniform difference-weight estimate
Let h(p)=ord_p(9) for primes p!=3. For fixed shift s and d, the congruence 9^b=s-25^d mod p has at most ceil(L_b/h(p)) solutions (zero if the right side is not in the nonzero subgroup). Thus the number of ordered pairs of shifts s,t with p dividing s-t is <= K L_d ceil(L_b/h(p)). For p<=sqrt(log N), h(p)<=p-1<=L_b for all sufficiently large N, giving <=2K²/h(p). For p=3 use trivial K².

As in Radomskii Example 3, sum_{p!=3} log p/(p h(p)) converges: primes of order at most H divide product_{j<=H}(9^j-1), whose log is O(H²). The classical bound sum_{p|m} log p/p=O(log log m) implies cumulative sum over h(p)<=H is O(log(H+2)); partial summation proves convergence. (The classical bound follows by splitting at log m and using the prime sum bound below it; the tail is <= log m/log m.) Applying Radomskii Lemma 2.1 with s=1, alpha=1/2, M=N to the positive differences |s-t| for ordered DISTINCT shifts yields

sum_{s!=t in B} |s-t|/phi(|s-t|) << K² + sum_{p<=sqrt(log N)} (# ordered distinct pairs p|s-t) log p/p << K².

This uses no assumption of independent residues or primes. The diagonal is excluded from the difference list.

## Second moment and conclusion
Radomskii Example 2 cites the uniform upper bound for pairs of primitive odd sums of two squares: for 1<=h<=N,

#{1<=m<=N: m,m+h in A} << (h/phi(h)) N/log N.

Here we require only the upper bound for a subset A_5; all off-diagonal differences are positive and <=N. Therefore sum_{n<=N} R(n)^2 << K N/sqrt(log N) + K² N/log N << K² N/log N, since K is of order log² N. Let threshold tau be half the lower bound constant in the first moment times K/sqrt(log N). Contributions from R(n)<tau total at most N tau. Cauchy–Schwarz applied to the remaining n gives at least c N of them; each has R(n)>=tau >> (log N)^(3/2). This proves the theorem using the quoted classical sieve and Radomskii estimate. Every counted shift has a distinct (b,d) and each A_5 residual gives an integer two-square witness.

## Interpretation and next concrete objective
The lower bound is a substantial improvement on simply counting isolated witnesses, but the same second-moment argument cannot infer density one from unspecified constants. Indeed this specific a=c=0, primitive-residual subfamily misses every n=1 mod3 with b>=1,d arbitrary (since 9^b=0 mod3 and 25^d=1 mod3, the residual is divisible by 3 and cannot be in A). b=0 can still help; this is not an obstruction to all Sun representations. To seek density one, incorporate all three parity choices and nonprimitive residuals; identify covariance terms from local factors, rather than assume a Poisson model. Investigate small-prime conditioning and weighted r2 correlations: Chamizo arXiv:2009.01667, https://doi.org/10.1007/s00009-021-01959-3 (abstract retrieved; full theorem audit pending). Fixed-shift two-square indicator asymptotics are delicate; November 2026 indexed preprint https://hexagonmath.org/pdf/2611.00672v1 explicitly states analytic inputs, not used as unconditional evidence. A density-one theorem still would not prove the pointwise conjecture. Next establish exact weighted first moment on primitive progression and assess whether centered variance can vanish after conditioning. No arbitrary new finite scan.

Finite Rust box injectivity and order-count diagnostics added, pending CI. They support elementary combinatorial components only; full analytic theorem not kernel checked. No novelty or award claim.
