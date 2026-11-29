# Rigidity in one two-basin 3-power relaxation

Date: 2026-11-28. This note continues the exceptional-basin and 3-adic
source analysis in `EXCEPTIONAL_BASINS.md` and `NO_THREE_BRANCH.md`. It proves
a restriction on one explicit *relaxed* two-exception family. It does not
establish that any other parameter in the family is realizable, and it does
not prove finiteness of unitary perfect numbers.

## Exact setup

Assume the exceptional components are $q_0=2^a$ and $q_1=3^e$, with
$a\geq1$, $e\geq2$, and the compressed integers lie in the relaxed
family

\[
 M_0=3\,2^{a-1},\qquad M_1=4\,3^{e-1}.
\]

These satisfy the product and strict ratio constraints, but those scalar
constraints alone do not certify a unitary-perfect number. Let $F_1$ be the
squarefree odd prime components in the basin rooted at $q_1$. Its defining
compression formula is

\[
 M_1=(3^e+1)\prod_{r\in F_1}\frac{r+1}{r}.
\]

Each $r\in F_1$ is an odd prime distinct from the exceptional base 3.

## Rigidity proposition

If this basin formula holds, then

\[
 e=2,\qquad F_1=\{5\}.
\]

### Proof

The 2-adic valuation of $M_1$ is 2, while each denominator $r$ is odd.
If $e$ is odd, $3^e+1\equiv4\pmod8$, so the root already contributes
all of $v_2(M_1)=2$. Every $r+1$ is even; therefore $F_1$ must be
empty. The formula would give $3^e+1=4\,3^{e-1}$, which reduces to
$1=3^{e-1}$, impossible for $e\geq2$.

Thus $e$ is even. Now $3^e+1\equiv2\pmod8$, contributing one factor
of 2. The remaining 2-adic budget is exactly one, so $F_1$ contains one
prime $r$, with $v_2(r+1)=1$. Cross-multiplying the basin formula gives

\[
 (3^e+1)(r+1)=4\,3^{e-1}r.
\]

Put $t=3^{e-1}$. Expanding and rearranging gives

\[
 (r-3)(t-1)=4.
\]

Since $r$ is a prime distinct from 3, $r\geq5$. If $e\geq4$, then
$t\geq27$, making the left side at least $2\cdot26>4$. Hence $e=2$,
and the equation forces $r=5$. Conversely, $e=2,r=5$ satisfies this
single-basin scalar equation: $10\cdot6/5=12=M_1$. $\square$

The scalar steps are formalized in `Reductions.lean` as
`three_basin_no_large_factor` and `three_basin_small_factor`. A pinned local
Lean run checked both; their reported axioms were only
`propext`, `Classical.choice`, and `Quot.sound`. The basin formula and the
valuation case split remain informal, so this is not a full Lean proof of the
proposition.

## Consequences for the other basin

The remaining condition is

\[
 M_0=(2^a+1)\prod_{s\in F_0}\frac{s+1}{s}=3\,2^{a-1}.
\]

Because $F_0$ contains no 3-component, exact valuations give

\[
 a-1=\sum_{s\in F_0}v_2(s+1),\qquad
 1=v_3(2^a+1)+\sum_{s\in F_0}v_3(s+1).
\]

If $a$ is odd, LTE gives $v_3(2^a+1)=1+v_3(a)$. Thus $3\nmid a$,
and no $s\in F_0$ is $2\pmod3$; all are $1\pmod3$. Every odd prime
factor of $2^a+1$ is in the basin support, so its quotient by 3 is
congruent to 1 modulo 3. Therefore $2^a+1\equiv3\pmod9$, hence
$2^a\equiv2\pmod9$ and $a\equiv1\pmod6$. In particular, odd
$a\equiv3,5\pmod6$ are excluded in this relaxed family.

If $a$ is even, the root contributes no factor of 3. Exactly one
$s_*\in F_0$ must satisfy $s_*\equiv2\pmod3$ and
$v_3(s_*+1)=1$; all other $s\in F_0$ are $1\pmod3$. The displayed
2-adic budget remains necessary in both parity cases.

The case $a=1$ gives the known number $90=2\cdot3^2\cdot5$, with
$F_0=\varnothing$ and $F_1=\{5\}$. This recovers a known example, not a
new one. For $a>1$, realizability of the forced $M_0$ basin is unresolved.

## Odd-exponent local closure obstruction

Assume the same basin realization and let $a$ be odd. LTE gives
$v_3(2^a+1)=1+v_3(a)$. The exact total 3-adic budget is one, so
$3\nmid a$ and no node $p\in F_0$ has $3\mid p+1$. Hence every
$p\in F_0$ is $1\pmod3$. For each such node, write
$p+1=2^b m$ with $m$ odd. Every odd prime factor of $m$ is a child
in the same basin, and is therefore also $1\pmod3$; thus $m\equiv1\pmod3$.
Since $p+1\equiv2\pmod3$, this forces $2^b\equiv2\pmod3$, so $b$ is
odd. In particular every $v_2(p+1)$ in this basin is odd.

This rules out any basin node $p\equiv19\pmod{24}$: such a prime is
$1\pmod3$ and $3\pmod8$, so $p+1$ has 2-adic valuation exactly two,
contradicting the odd-exponent condition. The scalar arithmetic is
kernel-checked by `successor_two_exponent_odd`,
`successor_two_exponent_of_mod_eight`, and
`no_successor_cofactor_at_residue_nineteen` in `Reductions.lean`.
Applying the local result to a basin node uses the informal fact that all
odd factors of its successor lie in the same squarefree basin.

As a consequence, for odd $a>1$ the root quotient
$Q=(2^a+1)/3$ cannot be prime. The earlier exact budget gives
$a\equiv1\pmod6$, so $Q\equiv1\pmod3$; also $a\geq7$ implies
$Q\equiv3\pmod8$. If $Q$ were prime, it would be a root node congruent
to $19\pmod{24}$, which the local closure obstruction excludes. More
generally the support of $Q$ cannot contain any prime congruent to
$19\pmod{24}$. This is a necessary factorization filter, not a bound on
$a$; composite quotients with the allowed residues remain unresolved.

Each prime in $Q$ is a squarefree node: the root's valuation at that prime
already supplies its unique incoming unit, so its exponent in $2^a+1$ must
be one. Thus $Q$ is the product of its distinct root primes.
There is also a size consequence. Let $R$ be the prime support of $Q$.
Because $Q$ is squarefree, its residue modulo eight is the product of the
root residues. Since $Q\equiv3\pmod8$ and each root $r$ has odd
$v_2(r+1)$, each root is $1$, $5$, or $7\pmod8$. A product of these
residues is $3\pmod8$ only if both the number of $5$ residues and the
number of $7$ residues are odd. Thus there are distinct roots $r_1,r_3$
with $r_1\equiv5\pmod8$ and $r_3\equiv7\pmod8$. They contribute
$v_2(r_1+1)=1$ and $v_2(r_3+1)\geq3$, respectively. Every other node
contributes at least one to the total $a-1$, proving
$|F_0|\leq a-3$. This strictly improves the direct bound
$|F_0|\leq a-1$ in this odd branch. The generic closed-profile theorem
`odd_basin_card_bound_of_closed_profile` kernel-checks the implication from
a root quotient equation, root inclusion, per-node successor factorizations
and congruences, and the exact valuation budget to this size bound. Its
product and sum sublemmas are `finset_prod_mod_eight_three_support` and
`finset_root_residues_imply_basin_size_bound`. Showing that an actual
unitary-perfect basin has this closed profile remains informal.

There is a sharper conditional consequence when the odd cofactor of a
squarefree node is represented by its distinct same-basin children. The root
`r_5 ≡ 5 (mod 8)` has successor exponent exactly one, so its odd cofactor is
`3 (mod 4)`. If that cofactor is the product of odd children, at least one
child `u` is `3 (mod 4)`. Since every node is `1 (mod 3)`, its residue is
`7 (mod 12)`; its residue modulo eight is therefore either 3 or 7. The
already checked exclusion of `19 (mod 24)` rules out 3, forcing
`u ≡ 7 (mod 8)`. If children are disjoint from roots, this `u` differs from
the root `r_7 ≡ 7 (mod 8)` already forced by the quotient. Both nodes
contribute at least three to the successor valuation sum. Together with the
baseline contribution one from every basin node, this gives
`basin.card + 5 ≤ a` (equivalently `|F_0| ≤ a-5`).

Lean checks this conditional implication as
`odd_basin_card_bound_of_child_profile`, using
`successor_two_exponent_of_mod_eight_five`,
`finset_prod_mod_four_three_support`, and
`finset_sum_ge_card_plus_four`. The child-product identity follows in Lean
from `prod_primeFactors_eq_self_of_squarefree`; the profile theorem assumes
that the cofactor is squarefree, its prime factors stay in the basin, and
those children avoid the root set. Deriving those facts from the exact
unitary-perfect factorization and unique incoming-unit rule is still open;
this is not yet a bound proved for an actual unitary-perfect basin.

The global factorization identity now supplies a formal generic piece of
that bridge. `unitary_product_identity_valuation_balance` applies a prime
valuation to `∏(q_i+1)=2∏q_i`. For a finite set of distinct prime bases with
prime-power components, `squarefree_component_incoming_valuation_sum` shows
that an odd exponent-one component receives total incoming valuation one.
Consequently each parent contributes exactly one when it contains that
prime, and `squarefree_component_has_unique_incoming_parent` rules out two
distinct parents. The same total of one forces an incoming edge, formalized
by `squarefree_component_has_incoming_parent`; thus each odd exponent-one
component has exactly one incoming parent in the full component graph.
`odd_cofactor_squarefree_of_incoming_balance` then proves the odd cofactor
squarefree, assuming every prime factor is classified as one of the
exponent-one bases. The remaining application work is to encode
the actual two-exception component set, establish same-basin membership, and
recover the exact basin valuation sum from the compressed identity.

## Two-exception cofactor support and root separation

The exact product identity now proves more of the missing profile. In a
finite component set of prime bases, assume every base is either 2, 3, or has
exponent one. If an odd cofactor `m` satisfies `m ≡ 1 (mod 3)` and
`2^b m = p^e + 1` for a component base `p`, each prime factor of `m` divides
that successor, hence the product of all successors. The exact identity
forces it to divide the component product; primality then identifies it with
a component base. The residues exclude the two exceptional bases, so its
component exponent is one. Lean checks this as
`odd_cofactor_children_classified_of_two_exception_identity`; combining it
with the incoming-unit theorem yields
`odd_cofactor_squarefree_of_two_exception_identity`.

There is also a formal root-separation result. If a cofactor child divides
the successor of an odd-basin parent and also divides `2^a+1`, then it has
two distinct incoming parents: that odd parent and the component with base
2. The exponent-one incoming budget rules this out. Thus
`odd_cofactor_children_disjoint_from_two_root_support` derives the
child/root disjointness used by the sharper bound.

The combined theorem `odd_basin_card_bound_of_two_exception_profile` now
proves `basin.card + 5 ≤ a` from the exact global product identity, the
2/3-exception exponent profile, the root quotient factorization, basin
residue conditions, and exact 2-adic basin sum. It derives cofactor
squarefreeness and root separation rather than assuming them. It still
requires that every cofactor child stay in the basin and assumes the exact
basin sum; neither has yet been derived from the actual unitary-perfect
component graph. The bound therefore remains conditional, and no uniform
bound or finiteness result follows.

The valuation-sum endpoint is now isolated as
`compressed_basin_identity_implies_v2_sum`. For an odd finite basin, the
conditional compressed equation
`(2^a+1) ∏(p+1) = 3·2^(a-1) ∏p` implies
`∑ v₂(p+1)=a-1`; the proof applies `v₂` and cancels the odd factors. This
does not derive that compressed equation from the actual component graph, so
the exact-sum obligation remains open at the graph level.

## Status and next test

An alternate route now derives the same budget directly from the full
unitary-perfect product identity. The Lean lemma
`odd_basin_v2_sum_of_component_partition` assumes the complete component
partition `{2,3,5} ∪ F_0`, exponents `a,2,1,1`, and oddness of `F_0`; applying
the 2-adic valuation then subtracts the known `3^2+1=10` and `5+1=6`
contributions and yields `∑_{p∈F_0} v₂(p+1)=a-1`. This removes the need to
assume the compressed identity itself, but the component partition and the
remaining residue/closure hypotheses still need to be derived from the
actual graph.

For odd `a`, the companion theorem
`odd_basin_one_mod_three_of_component_partition` uses the same partition and
full identity at the 3-adic valuation. The root `2^a+1` is divisible by 3,
and the separate `5+1=6` successor contributes one more factor; these exhaust
the total 3-adic budget 2. It follows that every residual prime base is
`1 mod 3`. This supplies the basin residue condition under the same explicit
partition hypothesis, but does not establish the partition itself.

Given that residue conclusion and factorizations `p+1=2^b m` with odd `m`,
`odd_basin_children_stay_in_residual_partition` proves child closure for the
same residual set. It only needs `m` to be indivisible by 3; this follows
from `p≡1 mod 3` and the factorization. The exact global identity classifies
each child as a simple component, while the unique-incoming-parent theorem
excludes the exceptional child 5 because 5 already receives an edge from 3.
Thus, under the complete partition hypothesis, the residue and child-closure
conditions of the conditional basin bound are both derived. Producing the
partition and the root-support factorization from an actual unitary-perfect
component set remains open.

The same 3-adic profile exposes the exact root valuation
`v₃(2^a+1)=1`. Consequently, for `q=(2^a+1)/3`, no prime factor of `q` is 3.
For any prime `r|q`, the global product identity first places `r` among the
component bases. The partition excludes 2 by parity and excludes 5 because
5 already has the distinct incoming parent 3. Hence every such `r` belongs
to the residual basin. Its exponent is one, and the incoming valuation
budget forces `v_r(2^a+1)=1`; since `r≠3`, this gives `v_r(q)=1`. Lean now
checks `odd_root_quotient_prime_factors_in_residual_basin` and
`odd_root_quotient_squarefree_of_component_partition`. Together with
`prod_primeFactors_eq_self_of_squarefree`, the latter gives the exact product
of the distinct root primes required by the conditional basin-size theorem.
These conclusions still assume the complete component partition and do not
prove it for an actual unitary-perfect number.

This narrows the explicit two-basin relaxation to a forced $3^2$-to-5
sub-basin and gives a mod-6 obstruction on odd $a$. It does not treat
general odd exceptional base $p\ne3$, more than two exceptional basins,
or non-relaxed compressed values. The result's novelty is unverified.

The next profile-level question is whether the exact identity can rule out or
constrain the remaining odd-`a` case, beginning with the forced residue
classes in `2^a+1` and their successor closure. The known `a=1` completion is
only a positive control; avoid another bounded seed search.

## Canonical residual basin under the two-exception profile

The explicit partition and successor factorizations can be removed from the
conditional size theorem once the two-exception exponent profile is assumed.
Let `s` be a finite set of prime bases, let `e` assign their exponents, and
assume

* `2,3 ∈ s`, `e 2 = a`, `e 3 = 2`, and every `p ∈ s` is either 2, 3, or has
  exponent one;
* `∏_{p∈s}(p^{e(p)}+1) = 2∏_{p∈s}p^{e(p)}`;
* `a ≥ 3` is odd.

Define the residual set
`B = {p ∈ s : p ≠ 2, p ≠ 3, p ≠ 5}`. Then

\[
|B|+5\leq a.
\]

The exact identity forces `5 ∈ s`: the prime 5 divides `3²+1`, hence divides
the product of successor factors; since it does not divide 2, it divides the
component product and therefore equals one of the prime bases. The assumed
profile then gives `e 5 = 1`. So `B` supplies the complete residual
partition without a separate partition hypothesis. For every `p ∈ B`, choose
the canonical cofactor decomposition
`p+1 = 2^{v₂(p+1)} ((p+1)/2^{v₂(p+1)})`; the quotient is odd by maximality of
the valuation. This removes the free `b,m` factorization parameters too.

Lean formalizes the support step as
`prime_dvd_successor_is_component_base` and
`five_mem_of_two_exception_profile`; `nat_two_adic_factorization` supplies
the canonical odd part. They compose through
`odd_basin_card_bound_of_two_exception_profile_canonical`. A fresh pinned
Nix Lean run passed, and the new declarations report only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` was reported.

This is still conditional on the exact two-exception profile, including the
claim that every other component has exponent one. The work does not derive
that profile for arbitrary unitary-perfect numbers, does not bound `a`, and
does not prove finiteness. The old partition gap is closed only inside this
assumed profile. Novelty and independent review remain outstanding. Next,
investigate whether the exact identity can rule out or constrain the remaining
odd-`a` profile itself, beginning with the forced residue classes in
`2^a+1` and their successor closure; avoid another bounded seed search.

## The root quotient forces `a = 1 mod 6`

For the exact two-exception profile, the prime factors of
`q=(2^a+1)/3` all lie in the canonical residual basin. Incoming-valuation
balance makes `q` squarefree, and the 3-adic profile puts each residual prime
in the class 1 modulo 3. Therefore `q ≡ 1 (mod 3)`, so
`2^a+1 = 3q ≡ 3 (mod 9)`. The period of powers of two modulo 9 is six;
among odd exponent residues, only `a ≡ 1 (mod 6)` gives this root residue.

`exponent_eq_one_mod_six_of_two_exception_profile` now formalizes this chain
from the exact product identity, without a separate partition or quotient
factorization hypothesis. It is conditional on the same explicit exponent
profile and does not bound `a`. The pinned Nix Lean compile passed; both new
declarations use only `propext`, `Classical.choice`, and `Quot.sound`, with no
`sorryAx`. The next question is whether this exponent class combines with
successor valuation budgets to force an `a`-independent restriction.

## The canonical residual cardinality is even

The exact 2-adic budget is
`sum_{p in B} v₂(p+1)=a-1`. For each residual prime write its successor as
`p+1=2^b m`, with `m` the odd part. Both `p` and `m` are 1 modulo 3, so
`2^b≡2 (mod 3)` and `b` is odd. Thus an odd exponent `a` makes the budget an
even sum of odd terms, forcing `|B|` even.

`odd_basin_card_even_of_two_exception_profile_canonical` formalizes this
directly from the exact product identity and exponent profile. It does not
assume the basin partition, arbitrary factorization witnesses, or child
residue facts: those are derived from the profile and incoming-valuation
balance. The result is a parity restriction only; it gives no uniform bound
on `a` and no finiteness conclusion.
