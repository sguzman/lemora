# Asymptotic obstruction to additive surrogate grouping

2026-11-28 UTC. The pair-group construction is sound but cannot prove the general 2n bound by summing separate cover sizes. This is an unconditional obstruction to the bound expression, not a counterexample to the Erdős–Surányi conjecture. Novelty unverified.

For n>=2 let A_n={3i+1:1<=i<=n}, M=3n+1. This is a primitive set (gcd(4,7)=1), in the intermediate regime for large n. For p prime define d_p=sum_{a in A_n} v_p(a) and c_p the minimum number of members of [1,M] whose p-valuations sum to at least d_p. For every fixed prime p>=5, the sequence 3i+1 runs through all residue classes mod p in each p consecutive indices, so d_p>=floor(n/p). Each selected member contributes at most one unit plus its valuation in excess of one. The total excess over ALL of [1,M] is

E_p = sum_{j>=2} floor(M/p^j) <= M/[p(p-1)].

Thus c_p>=floor(n/p)-M/[p(p-1)]. For any fixed finite set T of primes >=5, eventually all occur in A_n, and

liminf_{n->infty} (sum_p c_p)/n >= sum_{p in T} (1/p-3/[p(p-1)]).

The sum of reciprocals of primes diverges (Euler), whereas sum_{p>=5} 1/[p(p-1)] converges, bounded by the telescoping sum over integers >=5. Therefore sum_p c_p/n -> infinity: for every desired K choose a fixed finite T with the displayed lower sum >K, then take n sufficiently large. No uniform prime asymptotics or estimates for growing T are required.

For any singleton/pair partition, let c_G be the exact surrogate minimum covering all demands of group G. Each c_G>=max_{p in G}c_p>=sum_{p in G}c_p/2. Hence the optimized UNCAPPED additive grouping cost divided by n also tends to infinity. The actual implemented upper bound caps that cost at M; since M/n->3, eventually it equals M=3n+1>2n. The same obstruction applies to any fixed maximum group size k, replacing denominator 2 by k, even if all group costs were exactly transportable. It does not apply to a method accounting for the size of the union rather than its sum, or to a group size growing with n. Indeed at start L=0 the original A_n is a cover of size n; additive separate costs can badly overcount.

References: elementary divisor counting; Euler's divergence of the prime reciprocal series (classical). No inference from finite tests to asymptotics.

## Consequences and next directions

Close the universal additive surrogate-bound route. Retain exact bivariate transport, which is useful for restricted supports and as a building block. The obstruction demonstrates that merely improving singleton/pair costs or switching to bounded-size larger groups cannot settle the conjecture by summing costs. Next investigate a common selected set: shared valuation capacity, removal from the full interval, or simultaneous overlap certificates. In particular for M close to 3n, complement formulation requires removing M-2n positions whose prime-valuation sums fit surplus budgets V_p(I)-d_p(A); this is an exact reformulation, not yet a proof. Reassess feasibility after a bounded structural pass; no unbounded generic search. Full theorem Lean and novelty assessment still outstanding.
