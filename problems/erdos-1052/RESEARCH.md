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
  for fixed 2-component or fixed distinct-prime count. Proof
  audit pending. Wall, DOI 10.4153/CMB-1975-021-9, establishes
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
