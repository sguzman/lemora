# Central proper-divisor interval screen

2026-11-27. A different core-level exclusion approach, not a
new global search frontier. For odd m>1, write P for subset
sums of its proper divisors, T=sigma(m)-m, d=m-T. Say the
core has the interval property if T>=6 and P contains every
integer in [3,T-3]. Since P also contains 0,1,T-1,T, its
successive gaps are at most 2. The missing sum 2 is universal
for odd integers, as the only divisor below 3 is 1.

## Small-excess prime extension

Let m be deficient with d>=2 and interval property. Let q>=5
be an odd prime not dividing m, and suppose n=mq is abundant
with excess g=sigma(m)-dq satisfying 0<g<q. Then n is weird
iff g=2.

Proof: excess 1 is represented by divisor 1; excess 2 is
never represented for odd n. For g>=3, if d>=3, abundance
g>0 implies 2T=d(q-1)+g, so 2T>=3(q-1)+3=3q.
For q>=5, integrality gives T>=q+2, hence g<=q-1<=T-3.
If d=2, then g=2(m-1-q), an even integer. g>=3 implies
g>=4, so q<=m-3. Thus g<=q-1<=m-4=T-2. To strengthen
this last inequality, m and q are odd, so m-1-q is odd;
g>=4 implies g>=6 and q<=m-4, giving g<=T-3.
In either case g belongs to P, hence is represented by
proper divisors of n. This covers only q>=5, d>=2 and
g<q; no general nonexistence result.
For m=315, T=309, d=6 and the interval property holds.
The only possible boundary gap 2 fails divisibility
q=(624-2)/6. This reproduces a restricted exclusion.

## Propagation of the interval property

For any odd core with this property and prime q not dividing m,
the proper-divisor subset sums of mq equal
 P + {0,m} + qP.
The intervals [3,T-3] translated by successive qP elements
have gaps between starts at most 2q. If 2q<=T-5, they cover
[3,(q+1)T-3] with no integer holes. The independent divisor m
then gives a second translated interval. If m<=(q+1)T-5,
these overlap or touch, so the combined interval covers
[3,m+(q+1)T-3], exactly the new proper-divisor total minus
three. The interval property propagates. This is an elementary
interval argument related to practical-number subset sums;
originality unconfirmed.

Example: 315 extended by a prime q in [107,151] stays
deficient and retains the interval property (the two displayed
inequalities apply). In contrast 315*313=98595 is outside
this propagation range and has missing sum 630. This explains
why near-boundary and large-prime routes remain distinct.
No new candidate odd weird number or exclusion frontier.

Rust regressions: exact proper-divisor subset DP for 315,
its 9 prime extensions between 107 and 151, and small
odd controls, plus scalar implications for d>=3 and d=2.
Lean scalar coverage inequalities only; graph-free interval
proof is informal. Previous bounded search Rust passed
13 tests (46083529595); Lean pending at checkpoint.
Next: assess whether gap 2 and its fixed-excess equation
offer a credible distinct route or are already exhausted
in known literature. Do not prolong the stalled 630 search.

Follow-up: EXCESS_TWO_AUDIT.md records known near-perfect literature; interval Rust regressions passed 15 tests. Final Lean pending.
