# Sound exponent domains from required divisibilities

2026-11-27. Suppose a source base p must supply specified odd
prime powers r_i^h_i | p^e+1, each r_i distinct from p.
Set o_i=ord_{r_i^h_i}(p). The only nonidentity square root
of unity modulo an odd prime power is -1 (the two factors
x-1 and x+1 are coprime at r_i). Hence each requirement is
equivalent to e=o_i/2 mod o_i, provided o_i is even.

For a nonempty set of requirements, their simultaneous
domain is empty if any order is odd or if their 2-adic
valuations differ. Otherwise let L=lcm(o_i). Each L/o_i
is odd, so e=L/2 is compatible. Conversely each requirement
forces o_i|2e and v2(e)=v2(o_i)-1; consequently L|2e
and e=(L/2)*t for odd positive t. Thus the exact domain is
e=h*(2j+1), j>=0, h=L/2.

This also gives safe forced factors:
  p^h+1 divides p^e+1 for every exponent in the domain.
Factor p^h+1 to obtain guaranteed outgoing needs. Never
factor p^(lower bound)+1 unless the exponent domain justifies
it. If p odd and h even, the 2-adic contribution is exactly
1; if h odd it is exactly v2(p+1) (odd quotient). Thus an
unknown exponent may have an exact 2-adic budget contribution.
Multiple possible suppliers require branching or disjunction;
do not force every potential supplier. An incoming requirement
on a base gives only a lower bound on its exponent, not this
domain on its outgoing factors. Domain-empty is a sound
obstruction only for simultaneously REQUIRED outgoing edges.

Example: orders 2,6,10 imply exponents 15,45,75,...;
orders 2 and 4 cannot coexist. The algebra is elementary,
and originality unconfirmed. No uniform component bound.
The next step is to test whether propagating these domains
from genuinely forced edges can yield meaningful exclusions
without the previously invalid monotonicity assumption.

Controls compare exact residue domains for all pairs of
orders <=40, exponents <=1600, and small odd prime-power
moduli through exponent 3. Verify forced-factor identity
on small powers. Checked lcm overflow is explicit, not an
empty mathematical domain. Lean scalar checks (cube factor
and incompatible parity) only. Previous edge-order Rust
passed 7 tests; prior cut Lean job 140792465143 failed on
parsing (spacing/identifier around strict inequality).
Rewrote cut scalar proofs with spaced inequalities and
positive multiplication cancellation; new CI pending.
No claim that full Lean cut theorem passed yet.
