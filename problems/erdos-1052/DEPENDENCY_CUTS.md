# Weighted prime-dependency cuts

2026-11-27. Let n=product_i q_i be unitary perfect,
q_i=p_i^e_i, distinct prime bases, including q_0=2^a.
Define a digraph on bases, arc i->j of multiplicity
v_{p_j}(q_i+1)>0. All factors of q_i+1 are among the
bases by product balance. No loops since gcd(q_i,q_i+1)=1.
Every odd component points to 2.

For any nonempty proper subset U, write Q=product_{i in U} q_i,
S=product_{i in U}(q_i+1), I=product of prime powers flowing
from outside to inside and O=product flowing inside to outside
(each weighted by the arc multiplicity). All internal prime
valuations cancel, giving exactly
  I*S = 2^[0 in U] * O*Q.
Because each component ratio exceeds one and the full ratio
is two, 1<S/Q<2. Thus:
 - if 0 not in U: I<O<2I;
 - if 0 in U: O<I<2O.
In particular I and O cannot be 1: in either case the other
would lie strictly between 1 and 2 or below 1. Therefore every
proper nonempty cut has incoming and outgoing arcs, equivalent
to strong connectivity. For odd-only terminal SCCs (no outgoing
odd arc), O is a power of two and I is odd, lying strictly
between O/2 and O. For source SCCs in the odd subgraph, at
least one distinct prime factor of the seed 2^a+1 lies in each
source SCC, so their number is at most omega(2^a+1).
These are exact necessary conditions, not sufficient, and
do not bound a. They apply to arbitrary subsets, not just SCCs.

Primary-source audit: Maciejewski arXiv:2605.20475v2 HTML
https://arxiv.org/html/2605.20475v2 sections 1–1.1 explicitly
uses odd dependency source SCCs and seed 2^a+1; related
notions already present. No claim of novelty for connectivity
or weighted cuts; classical Subbarao-Warren and Graham
full-proof audit remains outstanding. Prior report on flawed
3-Higgs implication still needs line-specific inspection.

Exact bounded controls construct all arcs via trial division
and check reachability and every proper nonempty cut of the
five known examples (2+6+6+30+4094=4138 cuts). Arithmetic
uses u128, safe on these fixed fixtures only. Two Lean
rational scalar inequalities support cut bounds; not a full
formalization of valuation flow. CI pending.
Next: investigate odd SCC exponent parity, restrictions on
large prime bases and preprint bridge; seek a uniform bound
rather than relying on finite graph checks.
