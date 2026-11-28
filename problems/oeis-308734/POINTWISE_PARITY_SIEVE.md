# M3-D — Uniform small-prime parity sieve in logarithmic exponent boxes

2026-11-28 UTC. A pointwise partial-sieve count, not a representation theorem. Builds on SIMULTANEOUS_LOCAL.md and the separated boxes in SPARSE_SHIFT_DENSITY.md / THREE_EXPONENT_DENSITY.md. No novelty claim.

## Statement

Fix a primitive residue class j mod 8 (j in {1,2,3,5,6,7}), and use its collision-free exponent box B_n from the earlier notes, with N=n. Write h=2 for j=7 and h=3 otherwise, so K=|B_n| is asymptotic to a positive constant times (log n)^h. In the three-exponent boxes discard b=0,1 if present; this changes K by a relative O(1/log n) and ensures 9^b=0 mod 27. The two-exponent box already satisfies b>=2 for large n.

For a real cutoff y>=3 define Q_y=lcm_{p<=y,p=3 mod4} p²(p-1). Assume each inert prime p<=y has at least one unit base with nonzero Fermat quotient modulo p² among 9,25 (and additionally 4 for the three-exponent boxes). At p=3 base 25 suffices. Only the primes up to the chosen cutoff need satisfy this hypothesis.

If every exponent interval has length >=2 Q_y, then uniformly in the target n in the specified class, at least

2^(-h) K product_{p<=y,p=3 mod4} ((p-1)/p²)

distinct shifts s in B_n satisfy v_p(n-s) in {0,2} for every inert prime p<=y. Here K denotes the size of the trimmed box. In particular none of these primes obstructs representation by two squares. No assertion about larger primes.

For fixed 0<c<1/2 and y=c log log n, whenever the finite prime hypothesis holds, this lower bound is (log n)^(h-c/2+o(1)), uniformly in n (the o(1) is in the exponent, and this notation describes the size of the explicit lower bound, not the actual survivor count). This gives a deterministic pointwise supply of candidates beyond fixed-modulus local solvability.

## Proof

All exponents in the trimmed box give unit powers that are periodic modulo each p³ with periods dividing p²(p-1), by Euler's theorem. At the only inert nonunit base, 9 at p=3, the term is identically zero modulo 27. The additional coefficient 4^a causes no nonunit problem at odd p. Thus the full finite sieve condition depends only on exponent residues modulo Q_y; for unit powers this statement holds on the whole residue period, while for 9 at 3 use the constant zero rule rather than evaluating a small residue representative as a natural exponent.

Equip the h exponent residues modulo Q_y independently with uniform measure. Factor Q_y into prime powers. Reveal their primary residue components in increasing prime order. For any inert prime p<=y, all conditions imposed at earlier inert primes involve only exponent components at primes <p. The shift modulo p depends only on components at primes dividing p-1, already fixed. If n-s is nonzero mod p, the current condition v_p(n-s)=0 is automatic. Otherwise, choose a unit base B with v_p(B^(p-1)-1)=1, as hypothesized. Conditional on the fixed smaller components and on all other p-primary exponent components, the selected p-primary component is still uniform before imposing the p condition. Its power modulo p³ is uniform on the principal-unit coset 1+pZ/p³Z times its fixed unit residue: the cyclic p-Sylow subgroup has order p² and the base generates it after its prime-to-p component is fixed. Even if Q_y contains a higher power of p, reduction to this p² component is uniform. The coefficient of that power in s is a unit and is fixed by the other components, including the other exponent in the same product 4^a9^b if relevant.

Consequently n-s ranges uniformly over the p² multiples of p modulo p³. Exactly p-1 of them have valuation two, namely jp² for 1<=j<p. The conditional success probability is (p-1)/p². In either case the probability of success is at least that number, uniformly in all previously revealed exponent components, so successive conditioning gives the product lower bound for uniform residues modulo Q_y. This is not an assumption of independent local constraints: the fresh p-primary component is what supplies the bound. The same proof handles components at primes that are not inert by revealing them without imposing any condition.

Each actual exponent interval of length L>=2 Q_y contains at least floor(L/Q_y)>=L/(2 Q_y) representatives of every residue class. The Cartesian box thus contributes at least 2^(-h) K times the uniform-residue success probability. Box injectivity identifies tuples with distinct shifts. Since all shifts are O(sqrt n), the residuals are positive for large n.

## Cutoff size and asymptotics

By prime number theorem in the fixed progression 3 mod4, sum_{p<=y,p=3 mod4} log p=(1/2+o(1))y. The elementary divisibility Q_y | (product_{p<=y,p=3 mod4} p²) lcm(1,...,floor y) gives log Q_y<=(2+o(1))y, using the ordinary PNT in its Chebyshev-function form. Therefore y=c log log n with c<1/2 yields Q_y <= (log n)^(2c+o(1))=o(log n). Every actual interval has length asymptotic to a positive multiple of log n, so the required length condition holds eventually.

The product in the theorem is exp(-sum_{inert p<=y} log p) product_{inert p<=y}(1-1/p)=exp(-(1/2+o(1))y) by the same PNT and fixed-progression Mertens estimate. Substitution proves the stated lower-bound size. The PNT/Mertens inputs are classical and were already used in GREEDY_CRT_BARRIER.md; no new distribution theorem is assumed. For any fixed finite verified cutoff, the finite product is an explicit positive constant and the result holds unconditionally with respect to primes beyond that cutoff. A growing cutoff still needs its finite Fermat-quotient hypothesis, not a heuristic assertion of infinite absence.

## Exact remaining pointwise criterion

For the residual n-s, remove the single factor 2 in the j=3 box; the resulting odd integer m is 1 mod4 in every class. If m is not a sum of two squares, at least two distinct inert primes occur to odd valuation. Every survivor of this sieve has both such primes >y, with the smaller <=sqrt(m). Thus if ALL survivors fail, each has a composite inert-odd-valuation obstruction using two primes in the remaining range (y,sqrt n] for the smaller one. The sieve gives no bound on how many survivors can be covered by these larger primes. This is precisely where the approach falls short, and even a large number of surviving shifts does not imply any actual two-square residual.

The previous signed-divisor tail and this large-prime covering problem are alternative formulations of a genuine uniform gap; neither is solved here. Next consider uniform bounds on shared prime divisors via shift differences, or a rigorous obstruction to that strategy. Avoid indiscriminate finite scans. The finite regression below checks the prime-power conditional count and its product analogue for small complete periods, not the asymptotics or universal existence. Full formalization, independent review and novelty assessment remain outstanding.
