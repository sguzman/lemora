# Fixed-template translated lift obstruction

2026-11-28 UTC. Standard Bose–Chowla construction: take a primitive element theta of F_(q^3), use the discrete logarithms of theta+x for x in F_q in Z/(q^3-1). Reference: Nathanson, The Bose-Chowla argument for Sidon sets (2022), https://www.theoryofnumbers.com/melnathanson/pdfs/nath2022-198.pdf (indexed theorem and proof excerpt inspected; full proof not audited). The following obstruction is elementary and in fact independent of the B3 property of the base template. Novelty not established.

Let H>=1, S a subset of Z/H of size q. Take b disjoint integer blocks [t_i H+1,(t_i+1)H] with distinct nonnegative t_i, contained in [1,MH]. For each block choose a subset S_i of S and a translation a_i mod H, and put into that block the elements
u_i(x)=t_i H+1+rep(x+a_i), x in S_i,
where rep is the representative in [0,H-1]. Suppose their union A is B3 (repeated multisets allowed); hence it is B2 when nonempty.

For i!=j and x in S_i intersect S_j, the integer difference u_i(x)-u_j(x) is congruent to a_i-a_j mod H and lies in an interval of integer diameter 2H-2. It therefore takes at most two distinct values as x varies. If three distinct roots/labels are shared, two have equal differences, giving
u_i(x)+u_j(y)=u_i(y)+u_j(x)
for x!=y. The two unordered pairs are distinct because the blocks are disjoint and each u_i is injective. This contradicts B2. Thus |S_i intersect S_j|<=2. For the stricter lift requiring modular uniqueness even conditional on the pair of outer tags, at most one shared label is possible.

Let K=sum_i |S_i| and r_x=#{i:x in S_i}. Double counting gives sum_x binom(r_x,2)<=2 binom(b,2). Since r-1<=binom(r,2) for r>=1,
K<=q+b(b-1).
Also Cauchy-Schwarz gives K²/q<=sum_x r_x²<=K+2b(b-1), so
K <= [q+sqrt(q²+8q b(b-1))]/2 <= q+sqrt(2q b(b-1)).
No assumption of identical inner subsets.

## Consequences for the Bose–Chowla translated-template family

Here H=q³-1. With b fixed, M>=b, the coefficient K/(MH)^(1/3) is at most b^(-1/3)+o(1). In particular no improvement beyond 1 by this strategy when interval length is measured by the reserved blocks. With b->infinity but b=o(q^(3/4)), the second inequality shows the coefficient is O(b^(-1/3)+b^(2/3)/sqrt(q))=o(1). This latter statement assumes the same reserved-width normalization and no outer B3 condition. It is complementary to BLOCK_PACKING.md.

Multiplying all field elements theta+x in a fiber by a fixed nonzero field scalar is precisely a translation of its logarithm, so this also rules out the corresponding fixed number of scalar-multiplied lines. It does not rule out different algebraic templates (e.g. genuinely different field-linear directions), non-translation maps, variable-width encoding, or improved diameter of a single modular template. In particular the result is not an upper bound for arbitrary B3 sets or a refutation of their asymptotic conjecture.

## Verification
Block packing CI 46100075087 passed 6/6 tests. New exact finite test exhausts H=2..5, all pairs of label subsets and all translations of the full residue template, compares B2 via pair sums, and checks necessary overlap and union bounds whenever B2 holds. Further test uses an actual small modular B3 set and full translated copies. Pending CI. Next assess alternative algebraic construction and consolidate the research pass, unless a concrete credible new mechanism emerges. No claim of novelty or improved universal upper bound.

CI 46100207823 passed all eight tests. See AFFINE_DIRECTIONS.md for the different-direction tagged modular B2 success and B3 obstruction.
