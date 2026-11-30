# Cyclic slack and trimming nonperfect Sidon sets

2026-11-28 UTC. Extends SINGER_ARCS.md to arbitrary cyclic Sidon sets (unique nonzero ordered differences). No claim of novelty.

Let S subset Z/M have k>=2 points and t=M-1-k(k-1)>=0 unused nonzero residues. Let X_R(j) count points in a cyclic arc of R consecutive residues starting at j. For 0<=R<=M, write mu=kR/M. If C is the set of missing nonzero differences and c_R(d)=|[0,R) intersect ([0,R)+d)| in Z/M, then

sum_j (X_R(j)-mu)^2
 = (k-1)R(1-R/M)+t R²/M - sum_(d in C)c_R(d).

Indeed sum X_R=kR; sum X_R(X_R-1)=sum_(d realized)c_R(d)=R(R-1)-sum_(d missing)c_R(d). Subtract k²R²/M and use k(k-1)=M-1-t. The cyclic overlap formula is exact even when R>M/2. In particular the variance is at most (k-1)R+tR²/M.

Suppose one R-arc has deficit delta>0. For s=floor(delta M/(3k)), its s+1 contained arcs of width R-s each have deficit at least 2delta/3. As before s+1>=delta M/(3k); the same upper variance bound at width R-s yields

delta³ <= (27/4)(k/M)[(k-1)R+tR²/M].

One can retain the exact missing overlap term for a sharper instance-specific restriction. In the perfect case t=0 this recovers the previous cube bound. No distributional independence is needed.

## A wider construction obstruction

Suppose k tends to infinity, g=k-sqrt(N) tends to infinity with g=o(k), and a cyclic Sidon set of size k lives in modulus M=k(k-1)+1+t with t=o(kg). Since g grows, M>=N eventually and R=M-N=(2+o(1))kg. If a cut yields at least sqrt(N)-o(g) points, its deficit is at least (1-o(1))g. If also t=o(k²/g), then tR/M=o(k), so the slack term tR²/M=o(kR). The cube inequality again forces g² <= (27/2+o(1))k. Thus the obstruction extends uniformly to arbitrary cyclic Sidon sets with t=o(min(kg,k²/g)), not just Singer sets, and rules out this near-perfect trimming regime when g/sqrt(k) tends to infinity. The argument does not rule out large-slack moduli or interval constructions lacking a cyclic Sidon embedding.

## Exact collision and hole accounting for an interval lift

For an interval Sidon set A subset [0,N-1] with positive difference set D, choose M>=N. Modulo M no points merge, and each nonzero residue d has ordered-difference multiplicity 1_(d in D)+1_(M-d in D). Define C_M=|D intersect (M-D)|; this counts the residues with multiplicity two, including the self-complementary residue M/2 if present. Then the number of missing nonzero residues equals M-1-k(k-1)+C_M. In particular C_M>=k(k-1)-(M-1). Any deletion removing all modular collisions must remove at least C_M/[2(k-1)] points: each removed point is incident to at most 2(k-1) ordered pairs, and each collision needs at least one of its two ordered pairs deleted. This bound is only a capacity obstruction (it does not improve the unrestricted cardinality estimate). The exact hole identity is useful for diagnosing purported cyclic extensions without confusing integer Sidon with modular Sidon.

## Verification

Previous verifier jobs in 46101908976 and 46101986449 succeeded; full Lean runs pending at inspection. Added exhaustive cyclic slack and collision accounting tests over small groups and all small interval subsets. New CI pending. Next: reassess remaining asymptotic routes; consolidate manuscript and park if no credible mechanism beyond restricted cyclic and scalar relaxations. No prize solution or external submission.
