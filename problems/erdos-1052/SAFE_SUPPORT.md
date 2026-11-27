# Safe support and 2-adic budget propagation

2026-11-27. For even UPN n=2^a*product_{p in P}p^e_p,
put k=|P| and slack b=a+1-k >=0. Each odd base consumes
at least one unit of the 2-adic budget. If an exponent is
odd, its additional cost is v2(p+1)-1; if even, its
additional cost is zero. Thus if v2(p+1)-1>b, its exponent
must be even. More generally subtract the costs of already
forced odd exponents from b; sum of such costs cannot exceed
b. These conditions use exact parity, not provisional
exponent lower bounds.

For even exponent e, odd p gives p^e+1=2 mod 8, and p^e+1>2.
There is at least one odd target prime r in the support.
By EDGE_ORDERS.md every odd target satisfies
v2(r-1)>v2(e)>=1. For FIXED proposed support P, this bounds
j=v2(e) by max_{r in P, r!=p} v2(r-1)-1.
If the set is empty or max <=1, no even exponent is possible.
Odd exponent is a possible class only if its budget charge
fits. If neither is possible reject the fixed support.
If only one positive class j survives, e=2^j times an odd
integer; therefore p^(2^j)+1 is a guaranteed divisor,
and its odd factors must be present. If multiple classes
survive, DO NOT force p^2+1 merely from e being even.

Example: saturated support (b=0) containing only odd primes
3 mod 4 is impossible: each must have even exponent,
but no eligible odd target exists. For support {3,5,7} with
b=0, base 3 has only class j=1 and forces 3^2+1=10.
For {3,17} with b=0, possible classes are 1,2,3, not only
1; p^2+1 cannot be forced. These are necessary filters,
not sufficient tests. Unknown future support may supply
new targets, so do not use fixed-support exclusion on a
partial support unless all slots are exhausted. With only
a seed lower bound, safe unconditional parity uses
k>=#forced bases and hence an upper bound on remaining b.

Rust controls: all five known examples survive; explicit
saturated support obstructions and factorization of small
even powers. Previous exponent-domain Rust suite passed
10 tests (46085273737). Prior cut Lean still failed parser
at the old text; inspected committed source and found prior
regex replacement had not actually matched. This commit
replaces by explicit substring boundaries and checks it
did apply. New Lean scalar checks and Rust CI pending.
No general finiteness result or confirmed novelty.
Next: quantify what the necessary support filter excludes
outside the known component box, or pursue a different
analytic bound; avoid repeating existing searches.
