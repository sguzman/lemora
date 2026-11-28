# The branch with no factor 3: literature lead

Date: 2026-11-27. This note records a bibliographic lead, not an independently
verified theorem.

## Reported bound

The OEIS entry A002827 attributes to Amiram Eldar (2019) the statement that
if a unitary perfect number is not divisible by 3, then its exponent of 2 is
at least 144, it has at least 144 distinct odd prime divisors, and it exceeds
`10^440`. A search snippet from *Handbook of Number Theory II* instead
attributes to H. A. M. Frei the strict inequalities `m > 144`, `r > 144`,
and `N > 10^440`. The attribution and exact endpoint should be resolved from
the cited primary source before formalizing or relying on the stronger
version. The sources located so far are secondary:

- [OEIS A002827](https://oeis.org/A002827), comment dated 2019-03-05.
- [Handbook of Number Theory II](https://cjhb.site/Files.php/Books/%28Uncategorized%29/Handbook/Sandor-Crstici2004_Book_HandbookOfNumberTheoryII.pdf),
  §III.45.1 as indexed in search results.

The older primary source of Subbarao--Warren proves only that if `3 ∤ N`,
then the exponent `m` of 2 is even, every odd prime-power component
`p^α` satisfies `p^α ≡ 1 (mod 6)`, and at least one prime `p ≡ 5 (mod 6)`
occurs to an even exponent. It explicitly says that the authors could
neither find nor rule out an example with `3 ∤ N` ([Theorem 1, Lemma 2 and
the note following (3.10)](https://doi.org/10.4153/CMB-1966-018-4)). These
conditions are not a proof of the later numerical lower bound.

## Relevance to finiteness

Even if the reported Frei bound is correct, it constrains only the `3 ∤ N`
branch. The known five examples all lie in the `3 | N` branch, and the
finiteness question still has to control that branch as well. A lower bound
on `m`, `ω(N)`, or `N` is not a uniform upper bound, so it cannot by itself
settle Erdős #1052.

This does identify a possible structural divide for the current basin
approach: treat `3 | N` and `3 ∤ N` separately. For the latter, first trace
the reported bound and its exact hypotheses to a primary source; then check
whether its proof provides an argument that can be generalized to the
3-divisible branch. Do not present the secondary-source statement as a new
result or as a finiteness argument.

## Current status and next step

Primary source for the `144` bound not located in this pass; identity
(`Frei` versus `Frey`) and strict versus non-strict endpoints remain
unresolved. No new theorem, Lean formalization, computation, or manuscript
claim is made here. Next: trace the bibliography behind the reported result
and inspect its proof or full citation; if it does not expose a route that
applies beyond the no-3 branch, return to the exceptional-basin uniformity
question.
