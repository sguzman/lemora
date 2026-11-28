# Weighted sparse-shift variance — M3-C

2026-11-28 UTC. Same collision-free separated exponent box B_N from SPARSE_SHIFT_DENSITY.md, size K asymptotic to a positive constant times log² N. Define r(m)=number of signed ordered integer pairs with sum of squares m, extended by zero for m<=0 (thus omit zero residual, harmless for lower bounds). Define W_N(n)=K^{-1} sum_{s in B_N} r(n-s), 1<=n<=N. All shifts are O(sqrt N), equal 2 mod8 and, since b>=1, equal 1 mod3.

## Fixed congruence means and unavoidable variance

For fixed modulus q and residue t, let rho_q(t) count pairs (x,y) modulo q with x²+y²=t mod q. Counting lattice points in a disk by residue cosets yields
sum_{1<=m<=X, m=t mod q} r(m) = pi X rho_q(t)/q² + O_q(sqrt X+1).
The bound follows by covering the disk with squares of side q for each residue coset, with O_q(sqrt X+1) boundary cells. The zero point is removed. Shift by s and take X=N-s; for fixed q the mean of W_N conditional on n=t mod q differs by o(1) from pi/q times the average rho_q(t-s) over B_N. The global mean tends to pi.

Modulo 3, rho_3(0)=1, rho_3(1)=rho_3(2)=4. As s=1 mod3, limiting conditional means are pi/3 on n=1 mod3 and 4pi/3 otherwise. By conditional Jensen, the unconditioned variance has liminf at least 2pi²/9. More relevantly on n=7 mod8, rho_8(5)=16, and CRT gives rho_24(t-s)=16 rho_3(t-1). The mean on this progression tends to 2pi, but its three mod3 conditional means tend to 2pi/3 and 8pi/3 twice, so the conditional variance about 2pi has liminf at least 8pi²/9. Thus a global centered second-moment argument with constant mean cannot yield o(N) exceptional integers in this box. Positive variance alone does NOT imply a positive-density zero set, and all three means are positive.

## Exact second-moment limit in the full integer average

Chamizo, The Additive Problem for the Number of Representations as a Sum of Two Squares, Mediterr. J. Math. 19 (2022), 44, DOI https://doi.org/10.1007/s00009-021-01959-3, (1.2) and Theorem 1.1, full theorem inspected, gives for h>0, h<=O(sqrt N), x=N+O(sqrt N):
sum_{m<=x} r(m)r(m+h)= x C(h)+O_epsilon(h^epsilon x^(2/3)),
C(h)=8 f(v2(h)) sum_{q|h, q odd} 1/q,
f(v)=|2-3/2^v|.
Here theta<=7/64 and h^(3/2+3theta)<=x for large N. Use the classical diagonal bound sum_{m<=N}r(m)^2=O(N log N), e.g. Borwein–Choi, https://www.sfu.ca/~schoia/paper/dirichletsummary.pdf (indexed statement; proof not independently replayed). Since K~log² N, diagonal contribution to mean W_N² is O(log N/K)=o(1). For unequal shifts take x=N-max(s,t); replacing x by N costs o(N) uniformly since C(h)<=16(1+log N). Summed error divided by NK² is o(1). Hence
E_N W_N² = K^{-2} sum_{s!=t} C(|s-t|)+o(1).

The singular-series average has a finite limit, not merely a bounded limsup. For odd q define q'=q/3^v3(q), H(q)=ord_{q'}(9), with H=1 when q'=1. For fixed s and fixed d the congruence 9^b=s-25^d mod q' allows at most ceil(L_b/H(q)) b choices. Therefore fraction of ordered pairs with q|s-t (including diagonal as an upper bound) <=1/H(q)+1/L_b.

The series sum_{q odd} 1/(q H(q)) converges. First omit factors 3; moduli with order <=Y divide P_Y=product_{j<=Y}(9^j-1), log P_Y=O(Y²). Their reciprocal sum is <=product_{p|P_Y}(1-1/p)^(-1)=O(log log(P_Y+3))=O(log(Y+2)) by the classical Mertens bound (split at log P_Y, tail product bounded). Partial summation proves convergence; reintroducing powers of 3 multiplies by a geometric sum. For each fixed delta>0, the tail q>D, q<=N^delta contributes at most sum_{q>D}1/(qH(q)) + O(delta+1/log N). For q>N^delta dividing a nonzero h<=N, the tail is <=tau(h)N^-delta=o(1) uniformly by the standard subpolynomial divisor bound. Taking first N→infinity, then delta→0 and D→infinity establishes uniform vanishing of the divisor tail. In particular the full average of the odd divisor sum is bounded.

Replace f(v) by f(min(v,J)) with error O(2^-J) times the bounded average. At any fixed D,J the remaining expression depends only on residues of the two shifts modulo 2^J lcm(1,...,D). The distribution of each shift modulo a fixed modulus converges: powers have a finite initial nonunit transient followed by a periodic orbit; the growing b and d intervals average every eventual period uniformly. This holds jointly within each shift because the two exponent choices are independent and the box injective. Diagonal removal costs O_{D,J}(1/K). Thus each finite truncation has an explicit limiting expectation from a finite residue histogram. The uniform tail bounds prove that the limiting expectations converge as D,J→infinity and equal the full second-moment limit. This proves an exact convergent characterization of full-average variance (subtract pi²), not its numeric value.

## Limits and next objective

This uses actual weighted correlations, not conjectural indicator correlations. Full-average variance cannot vanish; the same is true on the target progression, as shown independently by the mod3 conditional means. The full-average limit alone is insufficient for density-one coverage. Next derive a periodic approximation in mean square by matching the singular-series limit to finite local conditional means (including the 2-adic factor). Then investigate positivity of the limiting conditional function on n=7 mod8 using all three allowed parity branches. Finite local solvability alone does not show positive limiting density; no independence of exponent choices across primes is assumed. A manuscript draft preserves the positive-proportion theorem and this new framework. Novelty, full Lean formalization, and independent proof audits remain outstanding.
