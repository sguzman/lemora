# Clebsch matching-side screening

2026-11-27. Primary prior art checked before selecting this direction:
Razborov, More about sparse halves in triangle-free graphs (2022),
https://people.cs.uchicago.edu/~razborov/files/halves.pdf, Section 3.
Theorems 3.3–3.8 cover induced-matching-free graphs, low edge density
rho <= (33-sqrt(161))/116, strongly regular graphs, high independence
alpha>=2/5, and girth>=5. Theorem 3.6 and Proposition 1.1 also give
quantitative bounds. Unequal Clebsch blow-ups need not be strongly
regular. The published theorem alone does not settle all such weights.
Recent computational census cormundus/erdos-128-census reports the
balanced Clebsch value 1/64 and numerical weighted searches, not an
explicit full weighted theorem in the retrieved summary. Search results
also include 2026 general-bound claims; their verification is not
established here. No claim of novelty from absence of a search hit.

## A sufficient continuous certificate

Represent Clebsch as the Cayley graph on F_2^4 with generators
1,2,4,8,15 (binary masks). For each generator g there is a parity
functional ell_g with ell_g(g)=0 and ell_g(h)=1 for the other four.
Masks are respectively 14,13,11,7,15. Each of the two parity classes
induces four disjoint edges in direction g. Given arbitrary nonnegative
capacities, denote a class's total mass by S and its internal edge
mass by Q (sum of four pair products). If S>=N/2 and 25Q<=2S²,
uniformly selecting fraction t=N/(2S) from that class gives
50 t² Q<=N². N=0 trivial. The exchange rounding reduction handles
integer capacities and floor half. This is a simple sufficient condition
on an entire continuous region, not a complete weighted graph proof.

Explicit unequal weights [2,4,8,5,10,5,14,15,10,10,14,15,1,3,10,7]:
N=133, max independent mass 53 (393 independent vertex subsets,
including empty), total edge mass 2885, direction 4 side 0 S=69,
Q=265. Thus alpha=53/133<2/5 and rho=5770/17689>0.1751; the certificate
works even though those two cited sufficient bounds don't directly
apply. This does NOT establish that no other existing theorem applies.
In particular check all other published inequalities and homomorphism
results before a publication decision.

Exploratory deterministic JS: 500 positive-weight vectors with entries
1..15, all pass; 123 have alpha<2/5 and rho>0.1752 and all pass.
A second search of 10000 sparse random vectors found seven failures of
the matching-side criterion, e.g.
[0,10,0,0,0,70,0,51,5,0,62,90,0,0,0,90].
Failures of this sufficient test are not counterexamples. Rust tests
check matching partitions, the explicit example, and the negative
control; Lean scalar lemma written. CI pending. Next: classify failures
after ALL known bounds, seek analytic proof of coverage or more
powerful witness patterns; do not spend a prolonged campaign before
checking novelty. No substantive complete new theorem or prize claim.
