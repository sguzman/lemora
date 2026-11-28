# The branch with no factor 3: primary-source audit

Date: 2026-11-27. The theorem below is transcribed from the primary-source
OCR, with its endpoint ambiguity recorded explicitly. The proof is not
independently reconstructed in full.

## Reported bound

The E-Periodica contents OCR prints the author as “Frey, H. A. M.” and lists
*Über unitär perfekte Zahlen* on page 95. The article OCR states the theorem
for `N = 2^m p_1^{a_1} ... p_r^{a_r}` unitary perfect with `(N,3)=1`; its
three conclusions are OCR'd as `m ... 144`, `r ... 144`, and `N > 10^440`.
The proof text says that `m,r` clear 143 and then invokes the evenness
congruences from Subbarao--Warren to obtain the displayed 144 bounds. Thus
the supported integer conclusion is `m ≥ 144` and `r ≥ 144`, not the strict
`>144` wording in some handbook transcriptions. The OCR's inequality glyphs
are damaged, so this endpoint reading is an interpretation of the proof,
cross-checked against the OEIS transcription; it is not a character-perfect
reading of the scan. The large-number conclusion is `N > 10^440`.

The primary OCR was retrieved from the official volume text file. Its
contents page confirms the author's spelling as **Frey** (not Frei). Article
text is page 95; the immediately following page entry has no OCR text for
this note. The page image itself was not inspected, so displayed exponents,
inequality glyphs, and some symbols remain susceptible to OCR corruption.
Primary source:

- [E-Periodica, *Elemente der Mathematik* 33 (1978), OCR for the volume](https://www.e-periodica.ch/download/edm-001:1978:33/ocr-fulltext),
  contents page III and article page 95, “Kleine Mitteilungen.”

Secondary transcriptions:

- [OEIS A002827](https://oeis.org/A002827), comment dated 2019-03-05.
- [Handbook of Number Theory II](https://cjhb.site/Files.php/Books/%28Uncategorized%29/Handbook/Sandor-Crstici2004_Book_HandbookOfNumberTheoryII.pdf),
  §III.45.1 (its `m>144, r>144` transcription conflicts with the proof's
  lower-bound progression and OEIS's `at least 144`).
- [E-Periodica, *Elemente der Mathematik*, vol. 33 (1978)](https://www.e-periodica.ch/view/edm-001/1978/33),
  volume scan/index.

## Proof outline and scope

Frey uses `φ_u(p^k)=1+p^{-k}` and the exact quotient
`φ_u(N/2^m)=2^(m+1)/(2^m+1)`. Under `3 ∤ N`, every odd prime-power
component with base `p ≡ 2 (mod 3)` has even exponent. The proof orders odd
prime-power components by size and compares their `φ_u` factors against a
reference set consisting of the first 136 primes `1 (mod 3)` and the squares
of the first six odd primes `2 (mod 3)`. The OCR gives the reference product
as less than `1.9994` and less than `2^143/(2^142+1)`. Combining this with
the required ratio forces the component count and 2-exponent past 143; the
evenness results in Subbarao--Warren then give the 144 lower bounds. A final
product estimate yields `N > 10^440`. Several symbols in the scanned OCR are
garbled, so this is a proof map, not a line-by-line verification.

The no-3 hypothesis is essential to the listed reference set: reducing the
unitary-perfect identity modulo 3 forces every `p^a+1` to be nonzero modulo
3 when `3 ∤ N`, hence odd-prime components `p^a` with `p ≡ 2 (mod 3)` have
even exponent. If `3 | N`, the right side is zero modulo 3, and at least one
component `p^a` with `p ≡ 2 (mod 3)` and odd `a` must instead supply a
factor of 3 through `p^a+1` (this can include the component with `p=2`).
This invalidates the same component lower-bound list. One
could split off that exceptional component and redo the product comparison,
but the article's estimate does not itself provide such a bound or an
argument for the 3-divisible branch.

More exactly, write `3^b || N` and the unitary-perfect identity as
`∏_i(p_i^{a_i}+1)=2∏_i p_i^{a_i}` over distinct prime-power components.
Taking `v_3` gives

`b = Σ_{i: p_i≡2 (mod 3), a_i odd} v_3(p_i^{a_i}+1)
   = Σ_{i: p_i≡2 (mod 3), a_i odd} (v_3(p_i+1)+v_3(a_i))`,

where the sum is over all prime-power components, including `p_i=2`.

The second equality is LTE for odd `a_i`; components based at 3 and at
primes `1 (mod 3)` contribute zero. This identity locates the 3-adic supply,
but by itself gives no uniform bound: a summand can grow with `v_3(a_i)` or
`v_3(p_i+1)`, and the identity alone does not control those parameters. Any
useful continuation must couple these source components to the other prime
valuations in the full product identity.

The immediate 2-adic coupling is exact but still parameter-dependent. Write
`S` for the odd-prime components `p^a` with `p≡2 (mod 3)` and odd `a`. Each
such component has `v_2(p^a+1)≥1`, while the complete identity gives
`m+1=Σ_{p_i odd}v_2(p_i^{a_i}+1)`. Hence `|S|≤m+1`. If `m` is odd, the
2-component also supplies 3-adic valuation
`v_3(2^m+1)=1+v_3(m)`; if `m` is even, it supplies none. Thus

`b = [m odd](1+v_3(m)) + Σ_{p^a∈S}(v_3(p+1)+v_3(a))`.

These balances connect the branches, but the count bound still grows with
`m`, and the valuation summands grow with the uncontrolled exponents and
prime bases. They yield no uniform basin bound on their own. The next useful
step would need a restriction on which of these 3-sources can simultaneously
supply the required valuations at other component bases.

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

The primary volume OCR and mathematical scope have now been inspected, but
the page scan has not been visually checked and the proof has not been fully
reconstructed. The author's spelling is confirmed as Frey. The strongest
readable conclusion is `m,r ≥ 144` and `N > 10^440`; the `>144` handbook
variant is not supported by the proof progression as OCR'd. The exact 3-adic
source identity was derived, but it supplies no uniform estimate without
constraints from the other prime valuations. No new theorem, Lean
formalization, computation, or novelty claim is made. Next: investigate
whether cross-valuation constraints on these 3-sources strengthen the
exceptional-basin bounds; otherwise return to the general exceptional-set
uniformity question. The no-3 comparison does not transfer as printed.
