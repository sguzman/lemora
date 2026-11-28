# Block theorem and large-shift lemma audit

Audit date: 2026-11-27. I checked Artyom Radomskii, *Additive complements to the primes and large gaps between Romanoff numbers*, arXiv:2610.14127v3 (1 Nov 2026), the current 32-page version: <https://arxiv.org/pdf/2610.14127v3>. This is a proof audit of the stated argument, not an independent referee report or a kernel-checked formalization. The v1 snapshot was not compared line by line with v3.

## Result and boundary

Theorem 1.1 gives a block of length

\[
H=\left\lfloor \frac{c_*\log X\log\log X}{B(X)+1}\right\rfloor
\]

outside \(\mathbb P+\mathcal B\), provided \(H\ge1\). Theorem 1.2 then forces \(B(X)\gg\log X\log\log X\) for an exact asymptotic complement. The paper explicitly leaves \(o((\log X)^2)\) open (p. 2, Theorems 1.1–1.2). Since \(\log X\log\log X=o((\log X)^2)\), this result does not decide the pinned #32 target.

## Proof map: Lemma 3.1, the large-shift input

The lemma concerns distinct shifts \(|s_i|\le e^{3x}\), with \(k\le\eta x\), and forms \(L_i(t)=b+Qt+s_i\), where \(Q=\prod_{p\le x}p\). It finds one \(t\le e^x\) so every form has a prime divisor in \((z,y]\), with

\[
z=x^6,\qquad y=\exp\!\left(\frac{x}{(\log x)^5}\right),\qquad D=e^{x/4},\qquad T=\lfloor e^x\rfloor
\]

(Section 3, equation (3.1), pp. 3–4; Lemma 3.1, pp. 3–4). The conclusion is divisibility; positivity and properness of these prime divisors are correctly deferred to the application (Remark 1, p. 3).

The proof proceeds as follows.

1. **Remove coincident roots.** Let \(\Delta=\prod_{i<j}|s_i-s_j|\), and omit primes \(p\mid\Delta\) from \((z,y]\). Since \(k\le\eta x\) and \(|s_i|\le e^{3x}\), \(\log\Delta=O(x^3)\). Consequently \(\sum_{p>z,\,p\mid\Delta}1/p\ll1/(x^3\log x)\), equation (3.2), pp. 3–4. For every retained prime, \(Q\) is invertible mod \(p\), each form has one root in \(t\), and the roots are distinct.

2. **Build the coefficient cancellation.** With \(P_0=\prod_{z<p\le y}p\), the divisor sums in Lemma 3.3 give
   \[
   U_0=\sum_{d\mid P_0}\frac1{\phi(d)}\asymp\frac{\log y}{\log z},\quad
   B_0=\sum_{\substack{d\mid P_0\\d>1}}\frac1{\phi(d)\log d}\asymp1,
   \]
   and \(\sum_{d>1,d\mid P_0}1/(\phi(d)(\log d)^2)\ll(\log x)^{-2}\) (Lemma 3.3 and (3.3), pp. 4–8). The estimate for \(B_0\) comes from grouping divisors by their largest prime: it is of order \((\log z)^{-1}\log(\log y/\log z)\), which stays bounded above and below because \(\log z=6\log x\) and \(\log(\log y/\log z)=\log x-O(\log\log x)\). Omitting the exceptional primes changes this sum by \(o(1)\), using (3.2) and (3.6), so \(B\asymp1\).

   The coefficients \(a(1)=1\) and \(a(d)=-1/(B\log d)\) for nontrivial \(d\mid P^*\) obey \(\sum_{d\mid P^*}a(d)/\phi(d)=0\), \(|a(d)|\le1\), and \(A=\sum a(d)^2/\phi(d)=1+O((\log x)^{-2})\) (Lemma 3.4, equations (3.7)–(3.9), pp. 8–11). The exact cancellation is what removes the mean of each local factor.

3. **Use a truncated nonnegative weight.** The local factors \(\psi_{i,p}\) have mean zero; distinct roots give the needed pairwise local moments (Section 3.3, equations (3.10) and following, pp. 11–13). The paper forms \(R(t)\) by summing products of these factors over pairwise-coprime divisor tuples whose total product is at most \(D\), and sets \(w(t)=R(t)^2\) (Section 3.4, equation (3.11), pp. 13–14). Expanding the truncated sum and comparing finite averages with complete residue-class averages incurs an error bounded by \(D^3/T\) (Lemma 3.6, pp. 13–16). This is exponentially small for the stated \(D,T\).

4. **Compare total weight with uncovered weight.** Lemma 3.8 proves \(S_1=(1+o(1))A^k\), uniformly for \(k\le\eta x\). The diagonal mass is \(A^k(1+o(1))\); discarded product tails are controlled by the exponential truncation parameter \(u=(\log x)^5/4\), collisions between coordinates by \(O(k^2/z)\), and residue-class correlation by \(O(k\log D/z)\) (pp. 18–22, especially (3.19)–(3.20)). Lemma 3.9 bounds the total weighted number of uncovered forms by
   \[
   S_2\ll kA^k\left(e^{-u}+\frac{(\log D)^2}{z^2}\right)+\frac{kD^3}{T}
   \]
   (equation (3.22), pp. 22–27). With \(z=x^6\), \(\log D=x/4\), \(u=(\log x)^5/4\), \(T\asymp e^x\), and \(k\le\eta x\), the ratio \(S_2/S_1\) is \(O(xe^{-(\log x)^5/4}+x^{-9}+xe^{-x/4})=o(1)\) (pp. 27–28). Since \(w\ge0\), \(S_2<S_1\) implies at least one \(t\) has no uncovered form. This completes the divisibility claim.

I traced the exceptional-prime estimate, divisor-sum normalization, coefficient cancellation, truncation/finite-average errors, and final comparison through the displayed bounds. I found no contradiction in these steps in this pass. That is a limited reading, not a guarantee of correctness of every estimate.

## Proof map: Theorem 1.1, from divisibility to an uncovered block

Set \(x=\frac13\log X\), \(Q=\prod_{p\le x}p\), \(M=B(X)\), and \(F(X)=\log X\log\log X\) (equation (4.2), p. 27). For shifts \(s=j-a\), the set \(S_0\) has at most \(HM\) elements. Averaging over residues \(r\pmod Q\) leaves a class for which the number of shifts not already hit by a prime \(p\le x\) is at most

\[
|S|\le HM\frac{\phi(Q)}Q\le c_*F(X)\frac{\phi(Q)}Q.
\]

Mertens gives \(\phi(Q)/Q=(e^{-\gamma_E}+o(1))/\log x\); since \(F(X)=3x\log(3x)\), this is \((3c_*e^{-\gamma_E}+o(1))x\), at most \(\eta x\) for the choice of \(c_*\) in (4.1) (equations (4.5)–(4.7), pp. 27–28). The remaining shifts therefore meet Lemma 3.1's cardinality hypothesis. Their size meets \(|s|\le e^{3x}=X\).

To make the divisors proper, the proof finds a gap \((u,v)\subset[X/2,X]\) containing no element of \(\mathcal B\), of length \(L\ge X/(2(M+1))\) (equation (4.9), p. 28). It selects a translate inside the middle third. The estimates \(Qe^x=X^{2/3+o(1)}\), \(y=X^{o(1)}\), and \(M,H\ll F(X)=X^{o(1)}\) ensure the block and its prime divisors fit strictly inside the gap (equations (4.10)–(4.15), pp. 28–30). For \(a\ge v\), the difference is negative; for \(a\le u\), it is greater than \(y\) but divisible by a prime at most \(y\), hence composite. This establishes the exact nonrepresentation claim, including \(a>X\) (proof end, pp. 30–31). Theorem 1.2 is then the direct contradiction with eventual full coverage (p. 31).

## Where the \(\log\log X\) factor comes from

The key scale is the **number of forms the large-shift lemma can handle**, not a new gain from the final contradiction. With the theorem's choice \(x\asymp\log X\), the primorial sieve leaves a proportion \(\phi(Q)/Q\asymp1/\log x\asymp1/\log\log X\) of the original shifts. The lemma handles only \(k\le\eta x\asymp\log X\) surviving shifts. Thus the pre-sieve shift budget can be as large as

\[
HM\asymp x\log x\asymp\log X\log\log X.
\]

Choosing \(H\) as a constant multiple of \(\log X\log\log X/(M+1)\) makes this bound uniform in \(M\), which yields Theorem 1.1. The gap-finding and translation estimates are not the source of the extra \(\log\log X\); they have ample room for polylogarithmic \(M,H\).

## Bottleneck and possible directions

This proof architecture does **not** presently imply a lower bound of order \((\log X)^2\). The theorem's block-length formula only gives a contradiction when its floor is positive, namely at the \(M\lesssim\log X\log\log X\) scale. At the larger hypothetical scale \(M\asymp(\log X)^2\), that formula gives a value below 1, so it cannot be applied with that prescribed block length. Even taking the shortest possible block, \(H=1\), the preliminary sieve leaves about \(M/\log\log X\asymp(\log X)^2/\log\log X\) shifts at this scale, while Lemma 3.1 handles only \(O(\log X)\) forms for \(x\asymp\log X\). Bridging that gap would require a substantially stronger large-shift covering result, a sharper sieve that lowers the survivor proportion while respecting the modulus/translation constraints, or a different argument exploiting additional structure of exact complements.

No such improvement follows from the estimates audited here. This is a bottleneck diagnosis, not an impossibility theorem: I did not find or prove a stronger lower bound, and did not establish that these methods cannot be extended. The argument already uses exact eventual coverage in Theorem 1.2; the weaker density-one/almost-complement setting does not supply the contradiction.

## Checked sources

- Radomskii, arXiv:2610.14127v3, especially Theorems 1.1–1.2 (pp. 2–3), Lemma 3.1 and its proof (Sections 3.1–3.7, pp. 3–28), and the proof of Theorem 1.1 (Section 4, pp. 27–31): <https://arxiv.org/pdf/2610.14127v3>.
- Companion Romanoff-gap paper, arXiv:2609.38408v1, Section 3, for the earlier large-shift/weight-construction setting: <https://arxiv.org/pdf/2609.38408v1>. The #32 paper supplies its own detailed adapted Lemma 3.1 proof; this audit relies on that in-paper proof rather than treating the companion result as a black box.
