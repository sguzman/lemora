# Fixed-prime-power matching partition

2026-11-28 UTC. Prior conflict-graph regressions 10/10 passed (run 46096875338). This note derives a restricted sufficient theorem, not the full Erdős #708 statement. No novelty claim; based on elementary greedy list coloring and matching.

Let A be a set of n distinct integers >=2, M=max A. Assume that for each prime p appearing in A there is a fixed power q_p=p^e such that v_p(a) is either 0 or e for every a. This includes all squarefree sets and arbitrary fixed powers. Write S(a) for its prime-type support and w_pq=|{a:p,q in S(a)}| for distinct primes. Choose a matching F of disjoint pairs of types. Partition each a into one bin q_p*q_q for each matched pair present, then singleton bins q_p for every remaining type. Total bin count B=sum_a |S(a)|-sum_{pq in F} w_pq.

## Uniform assignment theorem

For each matched pair, its mixed bins all have the same modulus q_p*q_q and their multiplicity is at most floor(M/(q_p*q_q)), by distinctness of A. In any interval of length M, assign each group's mixed bins to distinct multiples of that modulus. Different pair groups have disjoint prime supports and can overlap. For each type p, the number of mixed bins involving p plus the singleton bins of p is exactly |{a:p in S(a)}| <= floor(M/q_p). Now assign remaining singleton bins of p to distinct multiples of q_p outside positions already used by the mixed bins involving p. Other prime supports may overlap freely. Thus no two bins with a common prime are assigned to the same position. At each occupied position the assigned moduli are pairwise coprime, so their product divides the interval element. Their product over all occupied positions equals prod A. Therefore tau(A,I)<=B for EVERY shift I. In particular a maximum-weight matching with weight >=sum_a |S(a)|-2n certifies the conjectured bound for this input family.

This ordering is also accepted by the previous conflict peeling algorithm: mixed bins first (conflicts only within a pair group), singletons next (conflicts only earlier bins containing their own type). The bound is sufficient, not necessary; coincidences may reduce the occupied count below B.

## Corollary

If the entire input set uses at most four fixed prime-power types, choose any partition of the types into two groups of at most two (pair the groups of size two). Each input creates at most two bins, one per group. Hence tau<=2n uniformly, without any restriction on M or interval shift. Also, more generally, a matching that gives enough weighted savings certifies any number of types. For squarefree A with at most three types per input, it suffices for every triple to contain a matched pair. Fixed powers cannot silently be replaced by varying powers; the singleton extension relies on the same modulus for every occurrence of a type.

## Limits and algorithm

Exact maximum-weight matching for <=20 types implemented by bitmask DP (choose lowest vertex, leave unmatched or match to another vertex; memoize the remaining mask). Hard budget is on computed nonempty states; returns Budget without a partial optimum. It maximizes savings within this specific partition family, not the true cover number. Tests check all 32,767 nonempty subsets of the 15 nontrivial products of {4,9,5,7}, verify the general constructive criterion, compare a matching objective by hand, verify valuations across 101 shifts of a five-type control and give a structural barrier: take all ten triples on five primes. Every edge occurs in exactly three inputs and a matching has at most two edges, so optimal B=30-6=24>20. The partition still admits a valid cover of <=24; failure to certify 20 is not a counterexample to the conjecture. This barrier demonstrates that fixed disjoint pair selection alone cannot establish 2n even for squarefree triples.

Next pursue flexible pairing across input elements, especially degree-capacity cores with shared types; investigate whether local exponent-priority can be generalized. Don't repeat small-n record search. CI for four new tests pending. Lean formalization of the counting/assignment argument and LaTeX note after assessing substantive generality.
