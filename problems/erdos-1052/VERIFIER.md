# Exact unitary-perfect verifier

2026-11-27. Infrastructure only, not a new search frontier.
For n=product q_i with q_i distinct prime-power bases, unitary
divisors choose either the whole component or none, hence their
sum including n is product(q_i+1). Check equality to 2n with
checked u128, separately check prime valuations on each side
by exact bounded trial division of q_i+1. The valuation check
does not require computing n or the total product. Reject
unordered, duplicate or composite bases and zero exponents;
overflow and exhausted factorization/primality return explicit
Inconclusive. No probable-prime acceptance.

Known five positive controls including
146361946186458562560000 =
2^18 * 3 * 5^4 * 7 * 11 * 13 * 19 * 37 * 79 * 109 * 157 * 313.
All ordinary divisors of each control are enumerated independently
and tested with the original gcd-unitary condition; compare both
verifiers. Additional direct gcd scan for every n<=2000 is solely
a regression. No repetition of reported 10^7 component-box search.
No witness or finite upper bound for the general target.

Elementary known parity: if n odd and >=2 components, each
q_i+1 is even, so the product divisible by 4, impossible
for 2n. One component implies q+1=2q, impossible q>=2.
For even n=2^a * product odd q_i, valuation balance gives
sum_i v2(q_i+1)=a+1. Every term >=1, so k<=a+1 for k odd
components. This is not a uniform bound on a or k.
Three scalar Lean lemmas support these arithmetic steps;
full unitary product factorization and valuation identity
not formalized. CI pending.

Next: audit classical proofs and structural source-dependency
graph; aim at a uniform bound or rigorous new family.
Run: nix develop .#search -c cargo test --locked --release --manifest-path problems/erdos-1052/search/Cargo.toml
