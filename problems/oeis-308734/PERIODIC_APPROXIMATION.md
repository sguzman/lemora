# M3-C — Periodic approximation in mean square

2026-11-28 UTC. Follow WEIGHTED_VARIANCE.md and SPARSE_SHIFT_DENSITY.md; same separated box B_N, K~log² N, weighted count W_N. Derivation uses the previously audited Chamizo correlation input, not an independently formalized analytic proof. No novelty claim.

## Statement
For a positive modulus Q let mu_Q be the limiting residue distribution of a uniform shift from B_N (exists by eventual periodicity). Put
F_Q(t) = pi sum_s mu_Q(s) rho_Q(t-s)/Q,
where rho_Q counts two-square residues with multiplicity, and t ranges over Z/Q. These are nonnegative periodic functions with mean pi. Along the divisibility chain Q_j=j! (or any cofinal divisibility chain), the F_Q form a martingale on the profinite integers with Haar probability measure. They converge in L² to F, with
lim_{j→∞} lim_{N→∞} (1/N) sum_{n<=N}|W_N(n)-F_{Q_j}(n)|² = 0.
Consequently if F>0 almost surely on the residue class 7 mod8, then the exact Sun conjecture holds for a relative-density-one subset of that class. Positivity is a separate unproved obligation.

## Fourier kernel
Write e_q(z)=exp(2 pi i z/q), and for coprime a,q let G(a,q)=sum_{x mod q} e_q(ax²). The Fourier coefficient of rho_Q/Q at character a/q, q|Q in reduced form, is (G(a,q)/q)² (with a minus sign in the exponent depending on convention). Its squared modulus is
w(q)=1/q² for odd q, 0 for q=2 mod4, 4/q² for 4|q.
For q=1 use w(1)=1. Proof: |G|²=sum_{u,y} e_q(a(u²+2uy)); summing over y leaves only q|2u. For odd q this gives q. For even q it gives q(1+e_q(aq²/4))=q(1+(-1)^(a q/2)), yielding zero for q=2 mod4 and 2q for q=0 mod4.

Let c_q(h)=sum_{a mod q,gcd(a,q)=1} e_q(ah) be the Ramanujan sum. Parseval gives
E_Q F_Q² = pi² E_{s,t~mu_Q} K_Q(s-t),
K_Q(h)=sum_{q|Q} w(q)c_q(h),
where s,t are independent draws from the SAME joint limiting shift law (no independence across prime moduli is assumed). The kernel is real. Write Q=2^J R with R odd. By CRT multiplicativity,
K_Q(h) = A_J(h) sum_{q|R} c_q(h)/q²,
A_J(h)=1+4 sum_{k=2}^J c_{2^k}(h)/2^(2k).
For nonzero h, setting v=v2(h), the explicit Ramanujan sum at 2^k is 2^(k-1) if k<=v, -2^(k-1) if k=v+1, else zero. Thus A_infty(h)=|2-3/2^v| and |A_J-A_infty|<=2^(1-J) for J>=1. This is the same two-adic factor as Chamizo.

For the odd part, c_q(h)=sum_{d|gcd(q,h)} d mu(q/d), with mu the Moebius function. Consequently
sum_{q|R} c_q(h)/q² = sum_{d|R,d|h} d^(-1) sum_{k|R/d} mu(k)/k².
All terms in the inner sum are absolutely summable, bounded by zeta(2). For a fixed odd d, as Q runs through a cofinal chain with divisibility, the inner coefficient converges to product_{p odd}(1-p^(-2))=8/pi². Thus for fixed h!=0 the limiting pi² K_Q(h) is exactly C(|h|), Chamizo's correlation main term. The diagonal h=0 is not used in this pointwise limit.

## Justify averaging, not just formal kernel identity
WEIGHTED_VARIANCE.md proves the uniform tail statement
lim_{D→∞} limsup_{N→∞} K^(-2) sum_{s!=t in B_N} sum_{d|s-t,d odd,d>D} 1/d = 0.
It also proves the full-average second-moment limit from Chamizo, with O(log N/K)=o(1) diagonal term. For fixed Q, the average of K_Q over s,t in B_N converges to its mu_Q expectation by finite residue convergence; its diagonal contributes O_Q(1/K), so may be removed. To compare K_Q and C uniformly in the averaged sense, split the odd divisor expansion at D. The large-d tail is bounded by a constant times the displayed tail, using the absolute bound on inner coefficients and bounded A_J. For the finitely many d<=D, cofinal divisibility eventually includes all d and makes their coefficients arbitrarily close to 8/pi². The bounded averaged full odd divisor sum and the uniform two-adic error handle truncating A_J. First fix D, take Q along the chain, then D→∞. It follows that
lim_Q E_Q F_Q² = lim_N E_N W_N² =: L < infinity.
In particular the martingale is L² bounded. No interchange of diagonal h=0 with unbounded Q is required.

## Match projections
If Q divides Q', lifting a pair of residues modulo Q to Q' gives (Q'/Q)² preimages. This and compatibility of mu_Q under reduction prove that averaging F_Q' over lifts of a fixed t modulo Q yields F_Q(t). Thus the functions are conditional expectations of an L² martingale limit F, which is nonnegative. The previous lattice-point residue mean formula proves for fixed Q that
lim_N E_N W_N F_Q = E_Q F_Q².
Also E_N F_Q²→E_Q F_Q² by periodicity. Therefore lim_N E_N(W_N-F_Q)² = L-E_Q F_Q², which tends to zero. This proves the statement, including existence of the inner limit.

## Transfer to zero counts
For eta>0, on n=7 mod8 with W_N(n)=0 and F_Q(n)>eta one has squared approximation error >eta². By Chebyshev the upper density of such n is <=(L-E_Q F_Q²)/eta² (absolute density). For F_Q<=eta, by periodicity the absolute density within the progression is the corresponding Haar measure, using Q divisible by 8. In the limit Q→infinity this is at most P(n=7 mod8,F<=2eta)+o(1), by L² convergence. Therefore limsup_N N^(-1) #{n<=N:n=7 mod8,W_N(n)=0} <= P(n=7 mod8,F=0), by sending eta down to zero. The same bound holds for the true Sun exceptional set, which is contained in the weighted-zero set. This is a one-sided transfer; a limiting zero value does not force W_N=0 at finite N.

## Remaining positivity obstacle
Even positive F_Q on every finite residue class does not imply F>0 a.e. A nonnegative martingale can converge to zero on a set of positive measure, or even a.e. without L² boundedness. Here L² boundedness ensures mean pi and nonzero mass but not positivity on the whole target class. At a fixed shift, local inert-prime constraints are not independent after averaging over common exponents. Do not multiply marginal exponent probabilities. Next investigate a lower-tail bound for F via conditional second moments or local convolution; use the other parity branches if necessary. No density-one or full conjecture proof claimed. Gauss/Ramanujan finite regression controls added; the asymptotic argument is not kernel checked.
