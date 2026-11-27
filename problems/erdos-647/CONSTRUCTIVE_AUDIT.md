# Pass 2: constructive finite-window audit and parking decision

2026-11-27. Objective: assess whether the existing prime-cofactor construction can
provide an actual witness n>24 rather than a finite-window result. Budget:
source and elementary argument review only; no repeated large-range sieve.

Source: [Hughes conditional finite window](https://github.com/scottdhughes/erdos647-proof-chain/blob/main/docs/conditional_finite_window.md).
For K>=1, L=lcm(1,...,K), n=Lt, and 1<=k<=K, n-k=k*((L/k)t-1).
If each cofactor is prime and >k, multiplicativity gives tau(n-k)=2*tau(k).
The elementary bound 2*tau(k)<=k+2 holds for every positive k:
for k>=2 every divisor except k is <=floor(k/2), hence tau(k)<=floor(k/2)+1;
k=1 separately. This observation is an elementary derivation here, not
a novelty claim or a Lean-verified result.

Two gaps remain:
1. Simultaneous prime cofactors. The linear forms are locally admissible:
   t=0 mod p gives every form -1 mod p, so no prime is a fixed obstruction.
   This does not prove any positive t gives all primes or provide an effective
   search guarantee.
2. The tail k>K. Even if all first K tests pass, the full problem requires
   every k<n. Example K=1, t=30: n=30, cofactor 29 prime, first shift passes,
   but k=2 fails because tau(28)=6>4. Thus finite-window validity cannot
   simply be equated with a solution. The trivial bound tau(m)<=2 sqrt(m)
   would suffice to cover all k>=K+1 if 2 sqrt(n-K-1)<=K+3. At K=20,
   L=232792560, so even the smallest t=1 gives a left side above 30,000
   compared with right side 23. This particular universal tail bound does
   not bridge the gap. It is only a sufficient condition, not a necessary
   one or an impossibility theorem for stronger methods.

Historical prize: [Bloom's #647 statement](https://www.erdosproblems.com/latex/647)
records £25 for an example n>24. A proof of nonexistence or finite exclusion
does not establish eligibility for that offer. No award earned.

Decision: park after two initial research passes. The existing modular frontier
and large reported searches are already far beyond the reference scan. No
credible new constructive approach was identified within these passes. Revisit
if an effective prime-pattern construction, strong tail theorem or genuinely
new search-space reduction becomes available. This is not a claim of
mathematical exhaustion. Pending CI evidence remains to be collected.
