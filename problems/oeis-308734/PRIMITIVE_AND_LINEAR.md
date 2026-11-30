# M2-A / M3-B — Primitive residue obstruction and fixed linear similarities

2026-11-28 UTC. Two mathematical restrictions on proposed global proof mechanisms. Neither is a disproof of A308734. No novelty claim.

## 1. Stronger necessary exponent growth on n=7 mod 8

For n=7 mod8, the four square residues must be a permutation of (1,1,1,4). Indeed squares are 0,1,4 modulo 8; if the number of residues 4 is even, the remaining at most four ones cannot yield 7; if it is odd, exactly three ones are needed, forcing one 4 and three 1. Therefore (a,c) belongs to {(0,0),(1,0),(0,1)}: any exponent at least 2 makes its square residue 0, and both cannot be 1. Only b,d can grow without bound.

Let E>=2 and consider the distinct shifts S_E={4^a9^b+4^c25^d : (a,c) in this three-element list, 0<=b,d<=E}. Their number K is at most 3(E+1)^2; maximum at most 8*25^E. Assign a distinct prime p_s=3 mod4 to each shift. CRT provides n=7 mod8 and n=s+p_s mod p_s² for all s, with n in (max S_E,max S_E+8 product p_s²]. Each residual has p_s-adic valuation 1, impossible for a sum of two squares. As in LOCAL_ARITHMETIC.md, the fixed-modulus prime number theorem gives log n=O(E² log E), and n tends to infinity. Consequently along an unbounded sequence of integers n=7 mod8, every valid representation must have

max(b,d) >= C (log n / log log n)^(1/2)

for an absolute C>0. This improves the fourth-root bound from unconstrained four-exponent menus on this progression. Equivalently the larger restricted root must exceed exp(C' sqrt(log n/log log n)). No assertion of the existence of any representation on the sequence. It cannot defeat the full menu, since permissible exponents can be proportional to log n.

For comparison, a simple short-window sieve estimate: for p>5, if b ranges over L consecutive integers with a,c,d fixed, the equation n=4^a9^b+4^c25^d mod p has at most ceil(L/ord_p(9)) solutions, because the nonzero target after dividing by 4^a either belongs to the subgroup or does not. Similarly varying d gives ceil(L/ord_p(25)). On a square L by L exponent box the fraction of pairs rejected by p-divisibility is at most min(ceil(L/ord_p(9)),ceil(L/ord_p(25)))/L. The union bound for finitely many primes is sufficient only if the sum of these fractions is less than 1; it ignores even valuations, correlations and unsieved primes. This is a precise but weak short-window criterion, not a route to a uniform global proof by itself. Do not extrapolate finite coverage or assume independent primes.

## 2. Classification of universal fixed integer linear similarities

Let U={2^a3^b:a,b>=0}, V={2^c5^d:c,d>=0}. Suppose an integer 4x4 matrix T satisfies T^t T=m I with positive integer m, and for EVERY u in U, v in V, x,y nonnegative integers, its first output coordinate is, in absolute value, in U and its second in V. Signs of outputs are allowed, but restricted coordinates must be nonzero. The output assignment is fixed (not adaptive permutations). Then necessarily m=4^j for some j>=0. Conversely scalar multiplication by 2^j works.

Proof: each of U,V has at most O(log² X) members <=X. If either restricted row has a nonzero coefficient of x or y, fix all other inputs and vary that free input through 0,...,X. The absolute values of a nonconstant arithmetic progression have Omega(X) distinct values of size O(X), impossible. Thus both restricted rows depend only on u,v.

Now suppose such a row has both coefficients A,B nonzero. Fix u=1 and let v=2^k, so the output is |A+B 2^k|. For k>v_2(A), this has fixed 2-adic valuation v_2(A) (the valuation of a nonzero integer is taken on its absolute value). If the output belongs to U for all k, its odd part is a power of 3. The ratio of consecutive absolute values tends to 2, while it is an integral power of 3 (possibly negative exponent), impossible because 2 is not in the discrete set of powers of 3. The V case replaces 3 with 5. Thus each of the two rows has precisely one nonzero entry among the first two columns. Orthogonality of the rows follows from T^tT=mI (T invertible); their column positions must differ, and the square of each nonzero entry is m.

An off-diagonal assignment cannot work: a nonzero constant times v=5^d cannot lie in U in absolute value for every d (in fact already d=1 is impossible); the other row similarly fails on u=3. Thus the first two rows are diagonal with entries of magnitude sqrt(m). Testing u=v=1 forces sqrt(m) in U intersect V = {2^j}. This proves the classification. The bottom two coordinates may mix with one another, but do not alter the norm multiplier conclusion.

This rules out every fixed integer linear four-square similarity (including fixed quaternion multiplication) that is required to preserve the two restricted root types, in their assigned coordinates, on every valid input. It does NOT rule out transformations selected depending on the input, changing which coordinates are restricted, restricting the starting representation to a special subset, rational transformations with divisibility conditions, or nonlinear identities. Those are the meaningful remaining algebraic routes.

## Next branch
Investigate adaptive coordinate assignment and transformations preserving a special subclass; in particular whether a norm multiplier 3 or 5 can preserve a restricted coordinate by pairing a restricted root with one unconstrained root in a two-dimensional block, while transferring the other support to a different coordinate. Identify exact divisibility/representation hypotheses, not merely examples. Continue analytic branch afterward. M2-A local coverage remains conditional for repeated exceptional primes; no global proof from sieve bounds. Added exact tests for parity reduction and short-window order bound; CI pending. Previous local lifting CI 46103066954 passed, third-base verifier passed.

Follow-up: [ADAPTIVE_SIMILARITIES.md](ADAPTIVE_SIMILARITIES.md) extends the obstruction to finite rational menus with adaptive coordinate assignment.
