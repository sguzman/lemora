# Finite cutoff for broad two-port ring spectra

2026-11-27. Complement to TWO_PORT_RINGS.md. For a finite shifted
terminal spectrum A with min a>=2, max b>2a, define d=gcd{u-a:u in A}
and D=(b-a)/d. Assume d is a power of two (including 1) and divides a.
Then all rings with
  m >= max(3, ceil(3*d*D*(D-1)/(b-2a)))
contain a crossing dyadic cycle, irrespective of internal cycles.
This is a sufficient cutoff, not an optimal one.

Proof of coarse sumset saturation (standard additive-combinatorial
method): normalize T=(A-a)/d, so 0,D in T and gcd(T)=1.
Every residue mod D is reachable by adding elements of T: the
generated finite submonoid is a subgroup, and gcd=1 gives the whole
group. A shortest path to a residue uses at most D-1 additions
(no repeated residues). Choose such a representative s with
length t<=D-1, and s<=D(D-1)=C. If C<=x<=mD-C, choose s congruent
to x mod D; x=s+kD with k>=0. The count t+k is at most
(D-1)+x/D <= m, so pad with zeros to obtain exactly m terms.
D=1 is immediate since T contains 0 and 1. Therefore mA contains
every multiple of d in [ma+dC,mb-dC], since d divides a.

For the asserted m, mb-dC>=2(ma+dC). Put L=ma+dC>=6.
The least power of two >=L lies in that interval. It is divisible
by d since L>=a>=d and d is a power of two. Thus it belongs to mA,
and the exact two-port ring composition lifts it to a simple cycle.

This does not eliminate all ring sizes; it gives a finite search
cutoff for a fixed broad spectrum. The opposite cases b<2a or a
modular obstruction already give arbitrarily large avoiding rings
conditional on an internally dyadic-free block. The critical ratio
b=2a requires separate endpoint analysis.

Prior art: the general central-interval structure of higher sumsets
is classical, with much sharper bounds (Nathanson; Lev, The structure
of higher sumsets, Proc. AMS, DOI 10.1090/proc/16128, abstract
https://doi.org/10.1090/proc/16128). The elementary coarse proof
above is included for self-contained reproducibility; no novelty
claim for sumset saturation. Its application is a screening
criterion, not a solution to Erdos #64.

Rust exact synthetic spectrum regressions and Lean scalar bound
added; CI pending. Previous run 46080713688 passed 18 Rust tests
and all 13 supporting Lean lemmas with standard axioms only.
Next: audit critical b=2a and screen actual admissible two-port
gadgets. Stop prioritizing ring repetition if no credible block
construction exists.

Follow-up: see RING_CRITICAL.md for exact eventual fringe classification when b=2a.
