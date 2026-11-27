# Inverse two-prime extension by factorization

2026-11-27. Let m be a positive deficient core, s=sigma(m),
d=2m-s>0, and let g>0 be a missing subset sum of all divisors
of m. For distinct primes p<q not dividing m, both >g, the
proper divisors of mpq that do not divide m are >=p>g.
Hence if excess is g, mpq is weird. Exact excess equation:
  s(p+1)(q+1)=2mpq+g.
Equivalently
  (dp-s)(dq-s)=s(s+d)-dg = K.
This is a direct ring identity. On the branch dp>s (both
one-prime extensions deficient), K>0. Enumerate positive
factor pairs u<=v of K, keep u,v congruent to -s mod d,
recover p=(u+s)/d, q=(v+s)/d, check distinctness, primality,
coprimality and p>g. This is exhaustive on that branch
for a fixed core and gap, without scanning primes. K<=0
cannot yield this branch. Other signs and prime powers
are not covered. The factorization may itself be expensive
for large cores; the current test uses bounded trial division.
No graph of exponents or prime-search frontier is claimed.

Prior art: Amato–Hasler–Melfi–Parton arXiv:1803.00324 and
Melfi's conditional infinitude work treat multiprime
extensions; similar factorization methods for weird numbers
are standard. No novelty claim. ProofAtlas's September 7
research overview https://www.proofatlas.ai/collaboration/odd-weird-numbers/
reports an excess-630 route from m=98595=315*313 and missing
630. Independently reproduced here: s=195936,d=1254, and a
complete bounded divisor-sum DP shows 630 missing. The
general multiplier equation is 32656*sigma(t)-32865*t=105
for all prime factors of t greater than 630. Directly,
t=mpq/m=pq is impossible: even at p=q=631,
(1254*631-195936)^2>K. This weaker exclusion is a control,
not an improvement over their reported five-base lower
bound. Do not present it as novel. Since 32656 divisible
by 16 and 32865 congruent to 1 mod 16, any such t is 7
mod 16, and hence is not a square. Also 105 divides
sigma(t) by coprimality of 32656 and 105.

Rust tests compare factor-derived pairs with independent
prime scans for deficient cores m<=100, g<=20, p,q<=100;
no gap requirement in that identity regression. Core
fixture independently checks missing sum and two-prime
exclusion. Lean integer algebra only. Previous initial
CI 46082667678 both jobs passed; latest prime-extension
Rust passed, Lean pending. New CI pending.

Next: pursue modular/valuation restrictions on the
excess-630 multiplier equation or enumerate inverse-gap
cores with exact budgets outside Fang's domains. Do not
replicate the existing five-base exclusion as new work.
