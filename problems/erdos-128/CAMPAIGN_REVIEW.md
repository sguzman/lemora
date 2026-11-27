# Clebsch near-uniform range certificate

Let all 16 part weights lie in [a,b] with 0<a<=b and 4b<=11a.
Choose any of the five matching partitions, and its heavier side
of total mass S>=N/2. Its four matching pairs have sums p_i in
[2a,2b] and products q_i<=p_i²/4 by the square inequality.
Since (p_i-2a)(2b-p_i)>=0, summation yields
4Q<=2(a+b)S-16ab. The condition 25(a+b)²<=128ab suffices:
expand (8S-25(a+b))²>=0 and combine with that condition to obtain
8S²-50(a+b)S+400ab>=0, hence 25Q<=2S².

For the stated ratio, set d=b-a in [0,7a/4]. The difference
128ab-25(a+b)²=28a²+28ad-25d²
is at least 28a²-(63/4)ad>=7a²/16>=0.
The uniform matching-side construction therefore proves the sparse
half inequality for all such Clebsch weights (real and integer, by
the rounding argument in WEIGHTED.md). More generally the exact
range condition is 25(a+b)²<=128ab. For a=0 and 4b<=11a all weights
are zero, trivially handled. This elementary sufficient region is
not asserted to be new; no full weighted Clebsch theorem follows.
Two supporting Lean scalar lemmas and deterministic Rust checks
are added; CI pending.

## Campaign decision

Petersen is already covered by Razborov (PRIOR_ART.md). For Clebsch,
the ten-side method is provably not universal, while the degree-two
method has no counterexample in the bounded 3200-step search.
A proof across all 15 independent normalized weight coordinates
is not presently tractable with the available certificates. The
range argument is useful but does not materially reduce that
dimension or provide a route to the prize problem. Park #128
after a sustained campaign. Preserve all exact code, manuscripts
as reproduction notes, prior-art findings, and negative controls.
Revisit if a genuinely new universal inequality, symmetry-reduced
complete cone certificate, or credible uncovered structural family
becomes available. This is not abandonment, a disproof, or a claim
of exhaustion. No prize solution or novel theorem established.
Next candidate is #64, subject to a separate literature and exact
statement / reward-direction audit. Recent search results point to
arXiv:2609.04686 (claimed lower bound 24 for counterexamples),
and arXiv:2010.15802 (large average degree result); audit originals
before relying on them. The current official problem page was
blocked by robots in direct web retrieval; prize terms unverified.
