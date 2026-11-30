# Residue-conditioned signed packing and energy

2026-11-28 UTC. A conditional bound, not an unconditional improvement to Green/White. All arguments below are elementary consequences of signed packing and Parseval; novelty unverified.

## Corrected ordered count

The original signed-packing note's unordered count k²(k-1)/2 is correct. The ordered count tested in Rust was incorrect: each negative entry c has (k-1)² ordered choices for the two positive entries, so there are k(k-1)² good ordered triples, and k(2k-1) exceptional ordered triples. Their sum is k³. CI 46099742338 failed at this assertion (1/2 passed). Corrected assertion; multiplicity cap 2 and all asymptotic inequalities are unchanged.

## Exact finite product-group smoothing

Fix r>=2 and h a positive multiple of r. On Z x Z/r let H(x,i)=sum_{a in A, a mod r=i} 1_{0,...,h-1}(x-a). Use ordinary counting measure convolution on both groups. Write T=H*H*tilde H and P=H*H. The signed-triple centers with label j lie on the lattice j+rZ. Each good center has multiplicity <=2; the kernel K is the convolution of two h-interval indicators and one reflected indicator. Its translates over j+rZ sum to h³/r at every integer x (the first indicator sums to h/r, then convolve twice). Also max K<=h². Exceptional ordered triples total k(2k-1). Thus

T(x,j)<=2h³/r+k(2k-1)h²,
sum_{x,j} P(x,j)² = sum_{x,j} T(x,j)H(x,j)
<= kh[2h³/r+k(2k-1)h²].

Group Fourier Parseval decomposes r times the left energy into the ordinary energy plus nonnegative energies of all nontrivial residue-character weighted smoothings. This exact integer statement is tested for r=2,3,4; at r=2 the character is the sign by parity and the decomposition can be checked without complex arithmetic.

## Conditional asymptotic consequence

For a sequence of B3 sets with k/N^(1/3)->c>0, fix r. Pass to a subsequence on which the subprobability measures mu_i for scaled elements in residue i converge weakly on [0,1]. Write p_i=mu_i([0,1]), and mu=sum_i mu_i. A test-function Riemann sum of good ordered signed centers in residue j (spacing r/N) gives

nu_j = sum_{i+l-t=j mod r} mu_i*mu_l*tilde mu_t <= 2/(r c³) dx.

Exceptional mass O(1/k) tends to zero. Smooth every mu_i by the same probability box supported in [0,epsilon]; write f_i for the resulting densities, with mass p_i. The resulting signed convolution is nu_j smoothed by a mass-one nonnegative kernel, so the pointwise cap still holds almost everywhere. Integration against f_j and summation shows the total energy E=sum_j ||sum_{i+l=j} f_i*f_l||²_2 <=2/(r c³).

Define F_l(x)=sum_i exp(2pi i l i/r)f_i(x), and p_hat_l=sum_i exp(2pi i l i/r)p_i. Finite group Parseval gives rE=sum_l ||F_l*F_l||²_2. For l=0, F_0 is a nonnegative unit mass density supported on [0,1+epsilon], so energy >=M/(1+epsilon), where M is the established unit interval autoconvolution constant. For every other l, the complex convolution is supported on [0,2+2epsilon], with integral p_hat_l². Cauchy-Schwarz gives energy >=|p_hat_l|^4/[2(1+epsilon)]. Taking epsilon to zero yields

2/c³ >= M + (1/2) sum_{l=1}^{r-1} |p_hat_l|^4
>= M + (r sum_i p_i² - 1)²/[2(r-1)].

For r=2, this is M+(p_0-p_1)^4/2. In particular, any sequence attaining the Green/White energy ceiling for the TRUE constant M must become equidistributed in every fixed modulus. This is a necessary equality condition, not a proof such sequences exist or that every B3 set is equidistributed. Uniform residue distributions make the extra term zero, so the inequality alone gives no unconditional constant improvement. This argument concerns fixed r (not growing with N). It differs from ill-distribution results involving many primes and does not replace those results.

## Verification and next step

Corrected initial ordered count, added exhaustive finite residue energy test on valid subsets of [1,12], moduli 2..4 with h=2r, exact parity Fourier decomposition and Cauchy bound. CI pending. Next examine spatial rather than residue-conditioned packing: investigate whether the pointwise signed-triple potential can strictly exceed the minimum energy or whether an independent mixed-sign constraint is needed. No full prize solution or novelty claim.

CI 46099840472 passed all three tests. Follow-up POINTWISE_RELAXATION.md proves an exact rational upper certificate on the minimax relaxation and a compactness equality criterion.
