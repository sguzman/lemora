# Exact-coverage literature pass

Date: 2026-11-27. Scope: primary-source search for a consequence of exact
eventual coverage that could improve the surviving-shift count at the
`o((log X)^2)` scale or bypass Radomskii's large-shift lemma. No computation,
formalization, external contact, or dependency operation was used.

## Findings

1. **Ruzsa's exact-versus-almost distinction is quantitative but too weak at
   the target scale.** In *On the additive completion of primes* (Acta Arith.
   86 (1998), Theorem 2), if the missing counting function obeys
   `x-S(x) <= x^(1-logloglog x/loglog x)` for all sufficiently large `x`,
   then `liminf B(x)/log x >= e^gamma`. Exact eventual coverage is a special
   case. This gives only a constant-times-`log x` lower bound, and therefore
   is subsumed by Radomskii's `B(X) >> log X log log X`; even that stronger
   bound remains compatible with the pinned `o((log X)^2)` target. The
   theorem's proof is an explicit primorial-residue construction, but its
   output does not improve the survivor budget used in the later block
   theorem. Source: [Ruzsa, *On the additive completion of primes*]
   (https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8638.pdf), especially pp.
   269–270 and Section 3.

2. **Near-full-density complement results cannot be upgraded by their
   statements to exact coverage.** Kolountzakis (1996, Theorem 1) constructs
   an almost complement with `A(x) = O(log x log log x)` and exceptional set
   of upper density zero (indeed with `E(x) << x/log^M x` for each fixed
   `M`). Ruzsa (1998, Theorem 1) gives, for each `epsilon>0`, an almost
   complement of size `O(log x)` with lower density above `1-epsilon`, and a
   density-one version of size `O(omega(x) log x)` for arbitrary
   `omega(x)->infinity`. These results leave exceptional integers and do not
   imply the exact eventual property; their probabilistic covering estimates
   therefore do not provide a bound on the exceptional survivor count of an
   exact complement. Sources: [Kolountzakis, *On the additive complements
   of the primes and sets of similar growth*]
   (https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7711.pdf), Theorem 1 and
   Remark; [Ruzsa, *On the additive completion of primes*], Theorem 1.

3. **The current exact theorem is still the only located result addressing
   the block scale.** Radomskii's Theorems 1.1–1.2 give an uncovered block of
   length `floor(c log X log log X/(B(X)+1))` when positive, then use exact
   eventual coverage to contradict such a block. At `B(X)` near `log^2 X`,
   this block parameter is below one. The literature located in this pass
   supplies no separate exact-coverage estimate that increases the number of
   simultaneously covered surviving shifts or handles their large-shift
   tail. Source: [Radomskii, *A lower bound for additive complements to the
   primes*, v3]
   (https://arxiv.org/pdf/2610.14127v3), Theorems 1.1–1.2 and Sections 3–4.

## Conclusion and boundary

This pass found no new estimate that improves the `log^2 X`-scale survivor
count. It is a bounded literature finding, not evidence that no such
consequence exists. The exact/almost distinction matters: zero-density
exceptions, even with strong quantitative decay, are not finite exceptions.
No claim about the full conjecture or the impossibility of extending the
covering method follows.

## Next concrete step

If continuing #32, investigate an explicitly different input rather than
reparameterizing the same primorial sieve: seek a theorem controlling the
prime-divisor covering of large shift sets with cardinality
`k` substantially above `O(log X)` while preserving the needed modulus and
translation range. First check the references and stated limitations around
Radomskii's Lemma 3.1 for any such result; only then assess whether its
hypotheses can be met by the survivor set. Do not infer that exact coverage
alone implies a stronger estimate absent a proof.
