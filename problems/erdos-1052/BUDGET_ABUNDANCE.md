# Exact parity-budget abundance envelope

2026-11-27. For fixed odd prime support P and even component 2^a,
let b=a+1-|P|. Necessarily b>=0. If exponent of p is even,
the ratio 1+1/p^e <= 1+1/p^2, with additional 2-adic cost 0.
If odd, the ratio <=1+1/p, with cost v2(p+1)-1.
The sum of all additional costs must equal b, not merely <=b.
Thus the maximum odd-component abundance ratio at cost exactly b
is an upper envelope over all true candidates. Dynamic programming
over costs keeps the largest exact rational ratio per reachable
cost. Multiplying by (2^a+1)/2^a must reach at least 2; otherwise
the entire fixed-support family is impossible. Unreachable exact
cost also excludes it. The DP is sound because each ratio is
positive and each upper bound is attained at its parity-minimal
exponent, although those exponents need not satisfy other
prime-valuation constraints.

Example: a=1, P={3,13}. Ordinary odd-component bound
(4/3)*(14/13)=56/39>4/3, the target, so naive abundance passes.
But b=0 forces the exponent of 3 even; maximum
(10/9)*(14/13)=140/117<4/3. No such UPN. This exclusion
does not require enumerating exponents. It is weaker than known
global classifications; no new frontier or novelty claim.

Bounded diagnostic: all subsets of 2..5 primes from first 13 odd
primes (3 through 43); a=k-1..k+3, 11830 configurations.
A preliminary numerical upper-envelope scan using cost <=b
found 235 additional exclusions beyond the naive abundance
bound. Numerical count is exploratory only; exact Rust DP
uses equality of costs, so may reject more. The exact sweep and
positive controls are queued; report actual count after CI.
Checked u128 raw rational cross products may overflow; such a
case returns inconclusive. No search for new UPNs below known
component frontier. Budget cap 1024 for DP, finite fixtures.

Prior SAFE_SUPPORT Rust passed 13 tests, Lean still pending.
Earlier Lean runs failed on old cut text; last commit verified
replacement in source. New scalar lemma for envelope queued.
Next: measure exact exclusions, and seek a truly uniform bound
rather than another finite support scan. The cost-zero primes
p=1 mod 4 may have divergent reciprocal sum, so this envelope
alone cannot establish global finiteness; an additional
constraint on support size or seed a is needed.

Follow-up: exact BigInt parity-mask reference scan: 11830 configurations, 265 naive passes, 241 additional exact-cost exclusions; 24 survive. Rust CI 46085464917 passed 15 tests. This is a diagnostic, not a new UPN frontier.
