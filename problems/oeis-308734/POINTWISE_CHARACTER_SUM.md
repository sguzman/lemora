# M3-D — Uniform pointwise gap and common-cutoff character reduction

2026-11-28 UTC. Reassessment after the analytic density campaign. The target remains universal Sun A308734, not an almost-all substitute. This elementary exact reduction provides a distinct pointwise route and specifies what the previous weighted correlation theory does not establish. No novelty claim.

## 1. A common-cutoff identity with bounded error

Fix one of the six primitive residue classes r modulo 8. For n large in that class use the corresponding separated shift box B_n from SPARSE_SHIFT_DENSITY.md or THREE_EXPONENT_DENSITY.md, with N=n. Every shift is positive, distinct, and <= C sqrt(n) for an absolute constant C; let K=|B_n|. For r=3 use kappa=2, otherwise kappa=1. Then m_s=(n-s)/kappa is a positive odd integer equal to 1 modulo 4. Indeed the residual modulo 8 is 1, 2 or 5, and the r=3 family has residual 2. In particular the two-square count r_2(n-s) equals r_2(m_s) by the divisor formula, since the character modulo four vanishes on even divisors. Let chi be that character.

For m=m_s the exact formula r_2(m)=4 sum_{d|m} chi(d) and chi(m)=1 give
r_2(m)=8 sum_{d|m, d<=sqrt(m)} chi(d) - 4 1_{m square} chi(sqrt(m)).
The paired divisors have equal character; subtract the middle term once. Put X=sqrt(n/kappa). For each s, sqrt(m_s) lies in [X-O_C(1),X] uniformly. We claim that summing over B_n the error of replacing all sqrt(m_s) by X is O_C(1), not O(K).

If a divisor d of m_s lies between sqrt(m_s) and X, both d and e=m_s/d lie in [X-O_C(1),X]. Indeed d<=X, e<sqrt(m_s)<=X and e>=m_s/X >= X-C/sqrt(kappa). There are only O_C(1) integer ordered pairs (d,e) in this interval, and each fixes the product m_s and hence the distinct shift s. Thus the total number of extra divisors counted by the common cutoff is O_C(1). Also all square m_s have their roots in the same bounded-length interval, so there are only O_C(1) middle terms. Since |chi|<=1, the exact signed weighted sum satisfies

sum_{s in B_n} r_2(n-s)
= 8 sum_{d<=sqrt(n/kappa)} chi(d) #{s in B_n : s=n mod d} + O_C(1).

The d in the congruence may be restricted to odd d, because chi(d)=0 otherwise and multiplication by kappa is invertible modulo an odd d. The implicit constant can be made explicit by counting pairs in an interval of length C/sqrt(kappa)+2 and counting the square roots there. The sum of r_2 counts is nonnegative and a positive value supplies an exact Sun representation. No independence of shifts or averaging over n is used.

## 2. Exact small-denominator component

Let H_d be the eventual residue period of 9^b modulo d (ord after removing its 3-primary part), and similarly for each of the other bases. For a fixed odd d these periods are <=d, and the finite nonunit transient of each power has length <=log_2(d)+1. In each exponent interval of length L~log n, the empirical residue measure differs in total variation from its eventual uniform orbit law by O(min(1,(d+log(d+1))/L)): remove the initial transient, split the remaining interval into complete periods and a remainder. The bound applies whether the interval starts at zero or at a growing endpoint. The shift law is the image of the product of the independent exponent choices, so its total variation error is bounded by the sum of these errors.

Consequently for each fixed n and odd d<=D with D=o(log n),
#{s in B_n:s=n mod d}=K mu_d(n mod d)+O(K d/log n),
where mu_d is the eventual shift residue law for the chosen box. Injectivity of the box is used to count distinct shifts, not multisets. Summing with |chi|<=1 gives
sum_{d<=D} chi(d) #{s:s=n mod d}
=K sum_{d<=D} chi(d) mu_d(n mod d)+O(K D²/log n).
This estimate is uniform over target n; for example D=floor((log n)^(1/3)) yields o(K) error. It does NOT give a positive lower bound for the main character sum, and says nothing about the signed tail D<d<=X. The earlier local mean F_Q uses nonnegative finite-modulus two-square densities, whereas this sum is a truncated character-weighted divisor expansion; they cannot be identified without proof.

## 3. Exact sieve gap and a deterministic criterion

For these odd m_s=1 mod4, failure of the two-square condition implies an even, nonzero number of DISTINCT primes 3 mod4 appearing to odd valuation: reduce the prime factorization modulo four. Hence there must be at least two, so the smaller is <=sqrt(m_s)<=X. Equivalently if for any s no inert prime <=X occurs to odd valuation in m_s, then m_s is a sum of two squares. This reduces the pointwise obstruction to a bounded divisor range, but the range still grows as sqrt(n), far exceeding the small-denominator period control. There is no justified uniform cancellation estimate for the signed character tail.

A sufficient new pointwise route is a uniform lower bound, larger than the bounded common-cutoff error, for the full signed divisor sum in section 1, or a uniform positive lower bound for its normalized version after controlling the tail. Existing L² estimates permit rare exceptional integers and do not give either bound. The initial Banerjee sieve levels also fall far short of eliminating all unwanted prime factors. Even an unconditional density-one theorem would not provide a finite threshold without an additional uniform argument.

## 4. Formalization and next concrete work

Added Lean drafts for the complete primitive-core reduction, square residues mod 8, and the exact exponent restriction (a,c)=(0,0),(1,0),(0,1) on 7 mod8. CI with explicit axiom audit is pending; these are not claimed kernel-checked until the run succeeds. Added Rust finite regression for the bounded common-cutoff identity, not for uniform cancellation. Next investigate a genuinely uniform lower bound or a concrete obstruction to obtaining it from existing divisor/character estimates; audit the finite Lean results and consolidate the mathematical dossier. No new target activated and no full proof, novelty, or prize claim.
