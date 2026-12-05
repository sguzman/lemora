# A000166 H2 — pointwise composite-symbol obstruction

2026-12-05 UTC. Exact target remains `oeis-a000166.R1.H2.R4.H2`. This is a method limitation, not a counterexample to H2.

## Composite symbols are a sufficient but not necessary test

For odd r>=3 and even n>2r, let M=n-r. If Jacobi(-D_r,M)=-1 then a prime q|M has Legendre(-D_r,q)=-1, by multiplicativity. The converse is false: a zero factor or an even total multiplicity of negative factors can hide a witness.

We can explicitly obstruct the simultaneous composite-symbol certificate at all six offsets R={3,5,7,9,11,13} while retaining an actual witness at r=3.

Impose the following pairwise-coprime CRT conditions:

| modulus | n residue | purpose |
| --- | --- | --- |
| 8 | 4 | Jacobi(-2,n-3)=+1 |
| 5 | 3 | q=5 is an actual witness at r=3 |
| 11 | 5 | 11 divides D_5 and n-5 |
| 103 | 7 | 103 divides D_7 and n-7 |
| 37 | 9 | 37 divides D_9 and n-9 |
| 1468457 | 11 | 1468457 divides D_11 and n-11 |
| 457 | 13 | 457 divides D_13 and n-13 |

These moduli need only be pairwise coprime; primality of the masking divisors is not required. The derangement recurrence D_0=1, D_j=j D_(j-1)+(-1)^j gives D_3=2, D_5=44, D_7=1854, D_9=133496, D_11=14684570, D_13=2290792932. Each listed masking divisor divides the corresponding D_r. For n=4 mod 8, n-3=1 mod 8 and Jacobi(-2,n-3)=1. Every other composite symbol is zero because of its masking common divisor. For r=3 the actual prime witness q=5 exists since n=3 mod 5 and (-2|5)=-1.

The CRT progression is n=830032926941388 mod 1125301918197160. Every positive member above 10000 satisfies the range constraints. Independently computed exact BigInt recurrence, CRT and Euclidean Jacobi algorithm in chat returned [1,0,0,0,0,0] for the six composite symbols at the representative n. This is reproducible from the congruences and recurrence above; no Lean formalization or new Rust CI run.

Generalization: a finite set of composite-symbol tests containing r=3 and other odd offsets each admitting a pairwise-coprime odd masking divisor (also coprime to 5) can be obstructed by the same CRT construction. We do not assert that every finite offset set admits such divisors. Nor does this obstruct a genuine prime-factor test, as the construction itself has a valid witness. Future work should avoid mistaking failure of composite Jacobi certificates for a global exception.

## Next mathematical question

For actual witnesses, study adaptive offsets with primes dividing n-r, and seek a structural relation connecting the signed residue sequence across those primes. The sieve theorem already gives arbitrary fixed logarithmic savings; increasing finite bounds alone cannot finish the universal claim. Assess proof prospects at substantive checkpoints rather than endlessly adding small diagnostics.
