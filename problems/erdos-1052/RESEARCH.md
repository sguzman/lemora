# Erdős 1052 — unitary perfect numbers

2026-11-27. Active mathematical screening.
Exact target from FormalConjectures/ErdosProblems/1052.lean at
9097e2f90e66d2f6244209cb1c07f7120d17ec53:

    theorem erdos_1052 : {n | IsUnitaryPerfect n}.Finite := by sorry

The predicate requires n>0 and sum of proper unitary divisors equal
to n. A unitary divisor d divides n with gcd(d,n/d)=1. For distinct
prime-power components q_i=p_i^e_i the equivalent product identity
is product(q_i+1)=2*product(q_i). A sixth example alone does NOT
settle finiteness or infinitude.

## Literature and reward audit

- Maintained Erdős problem index search snapshot
  https://www.erdosproblems.com/1052 reports Guy (2004) attributes
  $10 for resolution to Carlitz, Erdős, Subbarao, and historical
  10 cents per example to Subbarao. Direct page 403, original
  offer and payment availability not independently verified.
  No lease, external submission or paid compute.
- Subbarao and Warren, Canadian Math. Bull. 9 (1966), 147–153,
  DOI 10.4153/CMB-1966-018-4: reported no odd examples, finite
  for fixed 2-component or fixed distinct-prime count. The
  primary-source theorem scopes and full limiting arguments have been
  audited; neither gives a bound uniform in its fixed parameter. See
  `EXCEPTIONAL_BASINS.md`. Wall, DOI 10.4153/CMB-1975-021-9, establishes
  fifth example is next after 87360. OEIS A002827 lists five:
  6,60,90,87360,146361946186458562560000.
- Wall (1987, 1988) reported sixth example must have odd component
  exceeding 2^15 and at least nine odd components. Graham (1989)
  classified squarefree odd part (6,60,87360). Verify primary
  papers before claiming new restricted results.
- July 29 2026 community AI working report
  https://www.erdosproblemaday.com/report/1052 reports CP-SAT
  exact valuation-model enumeration for all components <=10^7;
  only known five, solver-dependent result, not independently
  replayed. No redundant bounded-box search. Their report
  re-proves fixed-count finiteness and identifies uniform upper
  bound on omega(n) as equivalent to full finiteness.
- Maciejewski arXiv:2605.20475v2 (May 2026),
  https://arxiv.org/abs/2605.20475: bounded source-kernel search,
  seed classes through 10000, 3-Higgs prime set and cyclotomic
  auxiliary target; no finiteness proof. The July report flags
  a divisibility error in a purported 3-Higgs bridge:
  odd r|p-1 does not imply r|p^e+1 (congruence 2).
  Independently audit the actual proof before using any bridge;
  auxiliary computations need not be wrong. Do not assume
  global coverage from the bounded-box result.

## Initial screening plan

1. Exact factorized product verifier with valuation balance and
   independent original gcd-unitary-divisor controls on the five
   known examples. Checked u128 and explicit overflow/budget
   outcome; no blind search below existing box.
2. Derive directed factor-dependency and valuation constraints;
   audit Wall/Graham/Subbarao–Warren and the 2026 preprint before
   claiming improvements. Focus on uniform count or 2-exponent
   bound, not merely reproving fixed-count finiteness.
3. Investigate structural constraints on source cycles, prime-power
   exponents, and 2-adic balance; assess a distinct analytic or
   constructive route with explicit objectives and budgets.
No full solution. Activated after successful #470(i) final manuscript check; next exact product/valuation verifier.

## Literature audit and basin milestone — 2026-11-27

The Cambridge-hosted primary PDF of Subbarao–Warren (1966) confirms the
exact scope of its finiteness results: Theorem 3 fixes the exponent in
`2^m || N`, while Theorem 4 fixes the number of distinct prime factors.
Neither is uniform in the parameter being fixed. Graham (1989) classifies
the squarefree odd-part case and does not cover arbitrary repeated odd
components. See the primary papers at
[Subbarao–Warren](https://doi.org/10.4153/CMB-1966-018-4) and
[Graham](https://doi.org/10.1080/00150517.1989.12429544).
The full limiting subsequence arguments in Theorems 3--4 were checked;
their exact hypotheses and the non-uniform basin estimate are recorded in
`EXCEPTIONAL_BASINS.md`.

The exceptional-basin note and draft in `paper/exceptional-basin-reduction.tex`
record a conditional reconstruction and basin-compression milestone. An earlier
revision of this note incorrectly downgraded the even-basin external 2-adic
supply from two units to one. A subsequent exact divisibility check shows
that this downgrade was incorrect. The strict integer interval `2^a < M_0 < 2^(a+1)` rules out
`v_2(M_0)=a`: divisibility by `2^a` would give an integer quotient strictly
between 1 and 2. Thus `v_2(M_0) <= a-1`, and the other basins supply at least
two 2-adic units. The corrected scalar implication is kernel-checked in
`Reductions.lean`; basin construction and its product identity remain
informal. The Rust regression suite passed 18/18 locally. This is partial
structure, not a finiteness result; novelty is unverified.

Next: look for a uniform constraint on exceptional bases or the even
component exponent that can combine with the fixed-parameter theorems.
If no distinct route remains after a bounded pass, reassess whether #1052
should remain active or be parked.

## No-three branch primary-source audit — 2026-11-27

The E-Periodica volume OCR identifies the author as H. A. M. **Frey** and
contains his note on page 95. Its readable theorem hypotheses are
`N=2^m∏p_i^{a_i}` unitary perfect and `(N,3)=1`; it concludes lower bounds
`m,r ≥ 144` and `N>10^440`. OCR damages the inequality glyphs, but the proof
passes the bounds beyond 143 and invokes the evenness of `m` and `r` from
Subbarao--Warren, agreeing with OEIS's “at least 144” transcription. The
Handbook's `>144` version is not supported by that progression. Exact source,
transcription limits, and proof outline are in `NO_THREE_BRANCH.md`.

The method does not extend just by splitting off a `3^b` component. Modulo 3,
when `3∤N`, every odd base `p≡2 (mod 3)` must have even exponent, which gives
Frey's restricted comparison set (prime bases `1 mod 3` and squares of bases
`2 mod 3`). When `3|N`, the sum of the component valuations
`v_3(p_i^{a_i}+1)` equals `v_3(N)`; the positive summands come from
`p_i≡2 (mod 3)` with odd `a_i`, including the `2^m` component when `m` is
odd. This permits exactly the component type excluded in the reference set,
so the cited estimate supplies no lower bound for the 3-divisible branch. It
is a limitation of that proof, not a theorem that no adapted estimate
exists. More precisely, LTE gives
`v_3(N)=[m odd](1+v_3(m))+Σ_{p_i odd, p_i≡2 mod 3, a_i odd}(v_3(p_i+1)+v_3(a_i))`.
The immediate 2-adic coupling is `|S|≤m+1`, where `S` is the set of odd
prime-power components in that sum: each contributes at least one to
`v_2(p_i^{a_i}+1)`, and the full target valuation is
`m+1=Σ_{p_i odd}v_2(p_i^{a_i}+1)`. These balances connect the branches but
do not make them uniform in `m`, the odd exponents, or the prime bases. The
next pass should test whether order/congruence constraints on other prime
factors of each `p_i^{a_i}+1` sharpen the coupled basin budget. No new
theorem or novelty claim is made.

Next: test whether order/congruence constraints on other prime factors of
these 3-sources sharpen the coupled basin budget; otherwise return to the
general exceptional-set/2-exponent uniformity gap. At this checkpoint no Lean
formalization was warranted until a sharper lemma was identified.

## Two-basin 3-power rigidity — 2026-11-28

In the relaxed two-exception family `q_0=2^a`, `q_1=3^e`,
`M_0=3*2^(a-1)`, `M_1=4*3^(e-1)`, the exact basin formula for the
`3^e` root forces `e=2` and its squarefree basin to be exactly `{5}`.
The proof splits on `e` parity using the exact 2-adic budget. In the even
case a single squarefree prime `r` remains, and the formula reduces to
`(r-3)(3^(e-1)-1)=4`. The arithmetic implications are kernel-checked in
`Reductions.lean`; `nix develop -c lemora lean
problems/erdos-1052/Reductions.lean` passed and reported only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) or none. The basin
formula and valuation case split are still informal.

The other basin must then satisfy
`M_0=(2^a+1)*prod_{s in F_0}(s+1)/s=3*2^(a-1)`. If `a` is odd, exact
3-adic supply forces `a ≡ 1 (mod 6)`; if `a` is even, exactly one
squarefree base in `F_0` is `2 (mod 3)` and supplies one factor of 3.
The `a=1` instance is the known UPN 90; no new example results. For `a>1`
the squarefree closure remains unresolved. See `THREE_POWER_BASIN.md` for
the hypotheses, complete proof, formalization limits and open obligations.

Next: analyze the deterministic squarefree closure of `2^a+1` against the
remaining `M_0` budgets symbolically; retain 90 as a positive control and
avoid repeating bounded enumeration. This restricted result does not solve
the finiteness conjecture; novelty is unverified.

## Odd-a successor residue obstruction — 2026-11-28

In the same relaxed two-basin realization, suppose `a` is odd. The root
consumes the full 3-adic target, so every squarefree node `p` is `1 mod 3`.
Every odd prime factor of `p+1` is a child in the same basin; writing
`p+1=2^b m` with `m` odd therefore gives `m=1 mod 3`. Since
`p+1=2 mod 3`, `b` must be odd. If a node were `19 mod 24`, then
`p+1=4 mod 8` would force `b=2`, contradiction. The modular arithmetic
is kernel-checked by `two_pow_mod_three`,
`successor_two_exponent_odd`, `successor_two_exponent_of_mod_eight`, and
`no_successor_cofactor_at_residue_nineteen` in `Reductions.lean`; the
factor-closure transfer from actual basins remains informal.

Consequently, for odd `a>1`, the squarefree quotient `(2^a+1)/3` cannot be
prime or contain a prime `19 mod 24`. Its root primes multiply to `3 mod 8`
and each has odd successor valuation, hence their residues lie in
`{1,5,7} mod 8` and include both a `5` and a `7`. Those two roots contribute
at least four units to the total `a-1`, giving the necessary size bound
`|F_0| <= a-3`. The closed-profile implication is kernel-checked by
`odd_basin_card_bound_of_closed_profile`, using the product and sum lemmas
`finset_prod_mod_eight_three_support` and
`finset_root_residues_imply_basin_size_bound`. The remaining informal step is
proving that the actual squarefree basin of a unitary-perfect number satisfies
the profile's root factorization, same-basin closure, and exact valuation
hypotheses. This gives a factorization filter, not a uniform bound or a
solution; novelty is unverified. Next: formalize the basin-to-profile bridge
and test whether the forced root classes propagate through deterministic
closure beyond the local budget.

## Odd-a child propagation — 2026-11-28

Under an explicit distinct-child profile, the forced root `r_5 ≡ 5 mod 8`
has successor exponent one, so its odd cofactor is `3 mod 4`. A child product
with all children odd then contains some child `u ≡ 3 mod 4`. Since basin
nodes are `1 mod 3`, this child is `7 mod 12`; the established `19 mod 24`
obstruction rules out `u ≡ 3 mod 8`, leaving `u ≡ 7 mod 8`. If children are
disjoint from the root set, this is distinct from the other forced root
`r_7 ≡ 7 mod 8`. The two high successor valuations yield the conditional
bound `basin.card + 5 ≤ a`.

Lean checks `odd_basin_card_bound_of_child_profile` and its arithmetic
helpers with only standard axioms. It derives the product over the distinct
prime factors from squarefreeness via
`prod_primeFactors_eq_self_of_squarefree`. The theorem still assumes the odd
cofactor is squarefree, its prime factors belong to the same basin, and those
children do not belong to the root set. These conditions should follow from
the exact factorization and unique incoming-unit property in a two-exception
completion, but that bridge has not been formalized. Thus the stronger bound
is not yet established for actual unitary-perfect numbers.
Next: derive and check those graph/factorization facts, or identify a precise
counterexample to one of them, before using the stronger inequality in the
global campaign. No finiteness claim; novelty remains unverified.

## Valuation balance from the exact product identity — 2026-11-28

The exact UPN identity `∏(q_i+1)=2∏q_i` yields a useful formal structural
lemma. `unitary_product_identity_valuation_balance` proves, for any prime `p`,
that the sum of `v_p(q_i+1)` equals `v_p(2)` plus the sum of `v_p(q_i)`.
When components are represented by a finite set of distinct prime bases with
exponents and `p` is an odd exponent-one base, the RHS is one. Lean checks
`squarefree_component_incoming_valuation_sum`, then derives that each
successor containing `p` contributes valuation exactly one and that two
distinct parents cannot both contain `p`:
`squarefree_component_parent_factor_valuation_eq_one` and
`squarefree_component_has_unique_incoming_parent`. The total of one also
forces an incoming edge, formalized by
`squarefree_component_has_incoming_parent`; together these prove that every
odd exponent-one component has exactly one predecessor in the full graph.
`odd_cofactor_squarefree_of_incoming_balance` further shows that an odd
cofactor is squarefree once every prime in its support is classified as an
exponent-one component base.

This formally supports the unique-parent step in the forest picture. A new
two-exception bridge removes two assumptions from the earlier child-profile
bound. Under the exact global identity, prime component bases, and the
classification that each base is 2, 3, or exponent one,
`odd_cofactor_children_classified_of_two_exception_identity` proves every
prime factor of an odd cofactor congruent to 1 modulo 3 is an exponent-one
component base. The incoming-valuation balance then proves
`odd_cofactor_squarefree_of_two_exception_identity`. Also,
`odd_cofactor_children_disjoint_from_two_root_support` rules out a child
dividing both an odd-basin successor and `2^a+1`, because that would give the
exponent-one child two distinct parents.

These facts are composed in `odd_basin_card_bound_of_two_exception_profile`:
the conditional `basin.card + 5 ≤ a` now assumes child closure and the exact
2-adic basin sum, while deriving cofactor squarefreeness and root
disjointness from the global product identity and 2/3-exception profile.
Those two remaining basin obligations have not been derived from an actual
unitary-perfect component graph, so this is still not an actual-basin bound
or a uniform finiteness result. The next step is to derive child closure and
the exact basin sum from the compressed graph/product identity, or identify
which precise graph claim fails. The updated `Reductions.lean` passed the
local Nix Lean compile with only standard axioms. For commit
`505826bddefc0a97067e3e0affcd6e75014dc43c`, Erdős 1052 CI
(46168490224), Research manuscripts CI (46168490395), and Bootstrap CI
(46168490292) all passed. Novelty is unverified.

## Canonical profile-to-basin bound — 2026-11-28

The full partition assumption can be removed under the explicit two-exception
exponent profile. Let `s` be a finite set of prime bases satisfying
`∏(p^e+1)=2∏p^e`, with `2,3 ∈ s`, `e(2)=a`, `e(3)=2`, `a≥3` odd, and every
other base having exponent one. The identity forces `5 ∈ s`, since
`5 | 3²+1` and an odd prime divisor of any successor must divide the
component product. The residual set is `s` minus `{2,3,5}`, and Lean proves
`|B|+5≤a` without assuming a component partition, child closure, root
factorization, or arbitrary `p+1=2^b m` witnesses. The latter are chosen
canonically using `b=v₂(p+1)` and its odd quotient.

The exact declarations are `prime_dvd_successor_is_component_base`,
`five_mem_of_two_exception_profile`, `nat_two_adic_factorization`, and
`odd_basin_card_bound_of_two_exception_profile_canonical`. A fresh pinned
Nix run of `nix develop -c lemora lean
problems/erdos-1052/Reductions.lean` passed. The new declarations use only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears. The
result still assumes the two-exception exponent profile itself. It does not
derive that profile for arbitrary unitary-perfect numbers, bound `a`, or
prove finiteness; no novelty or independent-review claim is made. Next, use
the canonical basin and its odd successor valuations to study the remaining
odd-`a` profile structurally rather than by bounded enumeration.

## Root quotient fixes the exponent modulo six

Under the same exact two-exception profile, the 3-adic balance theorem gives
`v₃(2^a+1)=1` and places every residual component base in the class 1 modulo
3. The stronger residue follows from the root support: every prime divisor
of `q=(2^a+1)/3` lies in the residual set, and the incoming-valuation budget
makes `q` squarefree. Thus `q` is the product of distinct residual primes
and `q ≡ 1 (mod 3)`. Consequently `2^a+1=3q ≡ 3 (mod 9)`. Since powers of
2 have period six modulo 9 and `a` is odd, the only possible exponent class
is `a ≡ 1 (mod 6)`.

Lean now composes the canonical residual partition, root-prime support,
squarefreeness and product residue in
`exponent_eq_one_mod_six_of_two_exception_profile`. The supporting period
identity is `two_pow_six_mul_add_mod_nine`. The exact assumptions remain the
two-exception exponent profile and the global product identity; this does
not bound `a` or establish finiteness. The pinned Nix Lean compile passed;
the new declarations use only `propext`, `Classical.choice`, and
`Quot.sound`, with no `sorryAx`. Next use `a ≡ 1 (mod 6)` together with the
even-divisor budget to constrain possible successor valuations without
enumerating seeds.

## Even cardinality of the canonical residual set

The successor valuation budget is `∑_{p∈B} v₂(p+1)=a-1`. For each
residual prime `p`, write `p+1=2^b m` with `m` the canonical odd part. The
three-adic profile gives `p≡1 (mod 3)`; unique incoming valuation and child
closure give `m≡1 (mod 3)`. Hence `2^b≡2 (mod 3)`, so each `b` is odd. Since
`a` is odd, the sum `a-1` is even, and therefore the number of odd summands
`|B|` is even.

Lean proves the generic parity steps in
`successor_v2_odd_of_three_residues` and
`finset_sum_mod_two_eq_card_mod_two`, then composes them with the exact
component-partition valuation balance in
`odd_basin_card_even_of_component_partition`. The canonical specialization
`odd_basin_card_even_of_two_exception_profile_canonical` removes the
partition and cofactor witnesses under the two-exception profile itself.
This parity restriction does not bound `a` or prove finiteness. Next combine
the even basin size, `a≡1 (mod 6)`, and the individual odd successor
valuations to seek a uniform restriction on the profile.
