# Prime-extension exact decomposition and inverse-gap screen

2026-11-27. Fang arXiv:2207.12906v1, Sections 2–4, directly
inspected (PDF pages 3–7). Reverse search on ordered prime
factors; minimal odd weird is primitive abundant; prune
deficient descendants using a multiplicative abundancy upper
bound, and test abundance by complementary subset-sum DFS.
Reported 80 and 150 historical CPU-core years for the two
exclusions. Source https://arxiv.org/pdf/2207.12906; no replay
or certification of that large search attempted.

Related constructive prior art: Amato–Hasler–Melfi–Parton,
arXiv:1803.00324, Theorem 3.1, uses deficient cores and primes
with explicit intervals excluding sums. Section 1 reports
$10 for an example, $25 for a nonexistence proof (secondary
historical attribution; original payment terms unverified).
See also https://www.proofatlas.ai/collaboration/odd-weird-numbers/
for recent reported core-gap and progression methods, not
independently audited. Do not claim novelty of gap constructions.

Let m be positive deficient, s=sigma(m), d=2m-s>0, and q a
prime not dividing m. Then n=mq has excess A=s-dq and is
abundant iff dq<s. Write S for subset sums of all divisors of
m, P for subset sums of its proper divisors. Proper divisors
of n split disjointly into all divisors of m and q times the
proper divisors of m. Hence semiperfect iff
  n=x+q*y for x in S, y in P.
Since P is symmetric around its total s-m=m-d, replacing y
by (m-d)-y shows that semiperfect iff
  q*(d+y) belongs to S for some y in P.
This exact decomposition works for all new primes; it permits
reuse of core subset sums instead of testing each product afresh.

In the boundary range A<q, i.e. s/(d+1)<q<s/d, the complement
test simplifies further: semiperfect iff A belongs to S,
since every q-scaled divisor is >=q. Consequently a missing
positive subset sum g in S gives a weird number when
  q=(s-g)/d is an integer prime, q does not divide m, q>g.
Odd m and odd q would settle #470(i). This is an inverse
search from gaps rather than scanning primes; known gap
methods overlap and originality is unconfirmed. Example m=10,
s=18,d=2,g=4 yields q=7 and known even weird 70. Odd core
315 has s=624,d=6 and missing 2, but (624-2)/6 is not integral.

New exact finite controls compare the decomposition with
independent subset DP on all deficient m<=200 and new primes
<=47 for abundant products. No frontier search. Two scalar
Lean lemmas added. First verifier Rust run 46082667678 passed
4 tests, including 2,000 independent integer comparisons;
Lean status pending. Next: examine core-gap structure and
targeted search beyond known bounds; no naive enumeration.

Verification update: initial CI 46082667678 passed both Rust and Lean. See TWO_PRIME_EXTENSIONS.md for the two-prime factorization and prior-art core-gap fixture.
