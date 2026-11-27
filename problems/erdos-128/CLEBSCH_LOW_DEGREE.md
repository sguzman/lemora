# Low-degree support classification in Clebsch

2026-11-27. Given the strict adversarial counterexample to ten parity
matching sides, investigate ALL supports with induced maximum degree
at most d, rather than only a predefined list. A support is hereditary
under taking subsets, so it suffices to examine inclusion-maximal
supports. The weighted exchange reduction applies to each restricted
support at the ORIGINAL half mass, not half its restricted capacity.

Exact JS enumeration of 2^16 vertex subsets:
d=1: 2143 valid supports, 26 maximal (16 of size 5, 10 of size 8).
d=2: 8007 valid, 322 maximal (40 size 4, 192 size 6, 90 size 8).
d=3: 26659 valid, 1366 maximal (1350 size 8, 16 size 11).

Structural explanation for degree one: if a selected edge (u,u xor g)
occurs, every other selected vertex must avoid the open neighborhoods
of both endpoints. Their complement together with the two endpoints
is exactly the parity class ell_g=ell_g(u), hence the whole support
lies in one of the original ten classes. The remaining maximal
degree-one supports are independent: enumeration identifies exactly
the sixteen open neighborhoods (size five). Other independent
supports can be extended to a parity side. This last assertion and
full finite classification are computational, Rust verification
pending. Thus degree-one enlargement cannot resolve the adversarial
case (independence mass 64<80.5).

For degree two, enumerate the 322 maximal supports and use exact
fixed-target exchange enumeration, or equivalently enumerate all
full/partial selections with degree<=2 in the positive support.
JS exact doubled-mass minima: degree one 2098, degree two 1636,
degree three/unrestricted 1548. Original-unit costs 524.5,409,387.
Degree-two explicit doubled witness
[13,0,28,0,0,0,0,16,40,0,0,52,0,4,8,0].
Sum 161, cost 1636, support max degree two, threshold 4*161²/50.
This covers the adversarial example and is a strict improvement
over degree one. Rust classification and optimization regressions
queued. Degree-two supports consist of paths and cycles (and
isolated vertices). Next: derive an efficient parametric optimizer
for these supports, then test adversarially if the resulting class
could be universal. This finite classification and witness are not
a complete weighted Clebsch theorem; novelty not established.
