# Two-prime hinge dominance and asymptotic four-prime cover

2026-11-28 UTC. Prior 14/14 Rust tests passed (46096992216), including all 32,767 fixed-type subsets. This is an informal theorem derivation, not a claim to solve #708 in unrestricted inputs. Novelty unverified. Chen's LP duality and rounding (pinned paper dc150fd723184cc4e6f367aac6e7a8c9c7890f34, section 8) are prior art.

## Nonnegative divisor expansion

Let p,q be distinct primes, u,v>=0, t>=0. Define H(i,j)=max(0,ui+vj-t) for nonnegative integer i,j. H(0,0)=0. Single-axis increments A_i=H(i,0)-H(i-1,0), B_j=H(0,j)-H(0,j-1) are nonnegative. Mixed increments C_ij=H(i,j)-H(i-1,j)-H(i,j-1)+H(i-1,j-1) are nonnegative: for h(x)=max(0,x), h(x+u+v)-h(x+v)>=h(x+u)-h(x) since the increment h(y+u)-h(y) is nondecreasing in y. Telescoping in both coordinates gives

H(i,j)=sum_{a=1}^i A_a + sum_{b=1}^j B_b + sum_{a=1}^i sum_{b=1}^j C_ab.

Applying to i=v_p(k), j=v_q(k) yields a nonnegative linear combination of indicators of divisibility by p^a, q^b, p^a q^b. Every such divisor d has at least floor(M/d) multiples in any interval I of M positive consecutive integers, exactly floor(M/d) in [1,M]. Only finitely many terms need be retained for the two finite intervals, including those with d>M (nonnegative and zero contribution at origin). Consequently for any nonnegative u,v,t,

sum_{k=1}^M (u v_p(k)+v v_q(k)-t)^+ <= sum_{b in I} (u v_p(b)+v v_q(b)-t)^+.

Also top-r sums of w=u v_p+v v_q in I dominate those in [1,M] for all r: sum of the r largest nonnegative entries is min_{t>=0}(rt+sum(w-t)^+), pointwise comparison gives the result. This is weak majorization, not coordinatewise domination. The argument also covers single-prime support by v=0. General >=3-prime expansion is not automatically positive: h(x)=max(0,x-1) has third unit difference at zero 2-3=-1. This is an obstruction to this proof method, not a disproof of the hinge inequality for three primes.

## LP implication (rounding cost one per pair)

Take any subset A of distinct integers in [2,M]. For a pair {p,q}, let r be the count of elements in A divisible by at least one of p,q; d_p=sum_{a in A} v_p(a), similarly d_q. The fractional cover minimizes sum y_b subject to 0<=y_b<=1 and both valuation sums >=d_p,d_q. Feasible by full interval factorial dominance. LP dual (Chen): maximum over nonnegative u,v of sum_{a in A}w(a) - sum_{b in I}(w(b)-1)^+. Since the other n-r elements contribute zero, sum_A w <= r + sum_{k<=M}(w(k)-1)^+ <= r + sum_I(w-1)^+. Thus the optimal fractional cost is <=r. Choose an optimal vertex. At most two variables are fractional because all other active constraints are individual box bounds and there are at most two valuation rows. Rounding all positive entries up to one is feasible, and costs strictly less than fractional objective + 2 whenever there are fractional entries (zero fractional entries costs exactly objective). Integer cover size <=r+1. For one prime, nested maximal prime-power assignments give <=r exactly (or use one-row LP and strict rounding). Empty support costs 0.

Partition the relevant primes into disjoint singleton/pair groups. For each pair, obtain a set of at most r_g+1 selected interval elements, each singleton at most r_g, where r_g counts inputs intersecting the group. The union works: for each prime its group's selected set is contained in the union and valuations are nonnegative. Hence tau(A,I)<=sum_g r_g + number_of_nonempty_pair_groups. In particular any A using at most four distinct primes, with **arbitrary exponents**, has tau<=2n+2. This proves the asymptotic (2+o(1))n bound uniformly within that restricted class, not the exact 2n or unrestricted conjecture. It complements the fixed-type exact 2n result rather than replacing it. The same inequality provides a weighted matching optimization: grouping two primes saves the count of elements containing both but costs one extra rounding unit, so maximize sum of (co-occurrence count - 1) across disjoint pairs of prime types. This is an explicit finite optimization for the new bound, not yet implemented.

## Verification

Independent JS diagnostic: for M=2..60, p from {2,3,5,7,11}, q from {3,5,7,11,13}, p<q<=M, starts 0..p^e q^f-1 (e,f maximal powers <=M), weights (1,1),(1,2),(2,1),(1,3),(3,1), sorted prefix sums: 55,111,535 prefix comparisons passed. This is a finite diagnostic using uncapped actual valuations; the proof above handles every interval. Rust adds three regressions, including capped exact minimal profiles and small integer cover controls. Lean Hinge.lean records scalar supermodularity, monotonicity and third-difference obstruction; CI pending. This is not full Lean proof of LP, divisor expansion or restricted graph-free number theory theorem.

Next: verify Rust and Lean, implement pair-group matching bound for varying exponents; audit prior literature for two-prime hinge and seek elimination of the rounding loss or flexible grouping. Need a credible mechanism for growing prime support, not another finite record. No external submissions, award or novelty claim.

## Integer two-prime frontier and variable-exponent pairing — 2026-11-28 UTC

Implemented the already proved pair-group bound with maximum-weight matching (edge weight max(0, cooccurrence-1)); returns min(M, sum of support sizes minus optimum savings). This is a theorem-based upper bound, not exact tau. Same 20-type and explicit DP budget restriction as previous matching implementation. Pairs are prime labels, not fixed powers. Tested by independent exact interval DP in regression (pending CI).

To investigate eliminating the +1 rounding loss, define F_I(r,s) as the maximum total q-valuation among exactly r positions having total p-valuation >=s, or -1 if infeasible. Compare to F_[1,M](r,s) for every r=0..M and s=0..v_p(M!). If F_I>=F_[1,M] cellwise, any selection of r input positions in [1,M] has a simultaneous integer two-prime cover of <=r positions in I. This is stronger than convex weak majorization, which only controls support functions of the fractional feasible sets; it does not follow from the previous hinge proof. Because the frontier is monotone in supplies, the exact minimal profiles reduce every shift to finitely many cases. A 0/1 DP tracks max q-sum for exact selected count and p-sum saturated at v_p(M!); backward p-prefix maximization implements the >=s constraint. Compare full tables, not only random demands.

Independent JS diagnostic M=2..24, p<q in {2,3,5,7,11,13,17,19} with q<=M: 49,012 combined minimal profiles, 10,418,866 cells all satisfy dominance. Rust independent regression added. This does not establish an unrestricted integer theorem. New precise research question: prove or disprove integer two-prime frontier dominance (or just the weaker simultaneous cover for actual input demands). Explore exchange between the two valuation chains, disjoint high-valuation sets, and counterexamples beyond the verified range. If true, pairing four arbitrary primes would give exact 2n; if false, document the smallest certified obstruction and retain +1 rounding theorem. Avoid unbounded enumeration. No novelty claim.

Follow-up: INTEGER_DOMINANCE.md gives an informal general integer dominance proof using classical Bruhat rank order, removing the +1 per pair. Pending independent review and full formalization; earlier fractional result retained as independent argument.
