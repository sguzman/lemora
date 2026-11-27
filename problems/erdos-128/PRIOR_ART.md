# Prior-art closure: all Petersen blow-ups

2026-11-27. Primary source: Alexander A. Razborov, More about sparse
halves in triangle-free graphs, Sbornik: Mathematics 213 (2022),
arXiv:2104.09406. https://arxiv.org/abs/2104.09406
Published English text:
https://www.mathnet.ru/links/ca8790791e8d1930270b09a7b915cb53/sm9615_eng.pdf
Theorem 1.7 (restated as Theorem 3.6), Corollary 3.7, and Section 2
(half definition and odd-size rounding) were directly inspected.
Theorem 3.6 assumes relative independence number alpha>=3/8 and
bounds beta<=alpha(1/2-alpha)/2 in the nontrivial alpha<=1/2 case.
Corollary 3.7 explicitly covers all triangle-free graphs with
alpha>=2/5. The published statement is not limited to regular graphs.

Apply this to EVERY Petersen blow-up. Label the ten parts by the
two-element subsets of a five-element set. For each ground element i,
the four parts whose label contains i have no edges between them.
Every part belongs to exactly two of these five independent sets.
The sum of their sizes is 2N, so one has size >=2N/5. The blow-up is
triangle-free since three disjoint two-element subsets of a five-element
set do not exist. Razborov's corollary therefore applies for all
integer capacities, without any equality or exceptional-part restriction.
For odd N the source's fractional half convention implies a floor-half
by rounding down the single half-selected vertex. Rational weights
follow by scaling integer capacities; real weights follow by approximating
with rationals, taking a convergent subsequence of feasible witnesses
on the compact capped simplex, and passing to the limit in the quadratic
cost. Zero total is trivial.

Consequences: the one/two-exception results, light/heavy tail, and
full three-exception target are all implied by published prior art.
The residual six cells do NOT represent an open mathematical question.
Retain the explicit witnesses and computational methods as internal
reproductions and potentially useful alternative constructions; no
novel theorem or publication claim. Stop the Petersen-specific
subcampaign rather than spending more cycles filling a known result.
The full Erdos #128 remains open. Any novel use of these certificate
methods needs a family outside the known independence-ratio and other
published structural regimes. Candidate: weighted Clebsch blow-ups
or other base graphs of fractional independence ratio <2/5; verify
literature before pursuing (the unweighted strongly regular case is
already covered by Theorem 1.6). Do not assume this candidate is new.

Lean scalar star-weight averaging lemma added; it checks the arithmetic
reduction, not Razborov's theorem or the whole blow-up corollary.
The two compiled manuscripts are internal reproduction notes only;
their sources now explicitly identify the stronger prior theorem.
No prize solution. No new original mathematical milestone.
