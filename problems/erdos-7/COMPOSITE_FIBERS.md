# Pass 3 — composite-fiber capacity

2026-11-27. Objective: generalize the prime-fiber obstruction and measure incremental pruning. Budget: same conditional period sample through 10^6; no residue-assignment search.

For q>1 dividing L, partition Z/LZ into q equal fibers modulo q. Put g=gcd(m,q). A residue class modulo m meets q/g fibers, each in L/lcm(m,q) points by the generalized CRT. If g=1, it meets every fiber equally. Therefore each fiber has at least

U=max(0,L/q - sum_{gcd(m,q)=1} L/(mq))

points left by the coprime classes. Select U of these points per fiber. A remaining class meets q/g fibers and covers at most min(U,L/lcm(m,q)) selected points in each. Coverage requires

sum_{gcd(m,q)>1} (q/g) min(U,L/lcm(m,q)) >= q U.

This specializes to the prime-fiber inequality. Failure excludes all assignments, using the same extension-to-all-divisors argument as pass 2.

Independent JavaScript calculation on odd multiples of 45 through 10^6:
1529 pass density, 217 pass prime screens, 109 pass all composite-divisor screens. Additional 108 rejected. Example L=10395, q=9: U=582, cap=5196, required=5238. Rust regression pending. This sample uses the reported 45 necessary condition for benchmarking only; no reliance on it for the general inequality.

Literature comparison: https://erdosproblems.ai/wiki/library/covering_systems/ozturk_2026_closed_form_nonexistence_odd_covering_systems describes CRT grid and matching certificates and claimed exclusion below 11,486,475. The summary explicitly says the proof is not verified there. https://doi.org/10.13140/RG.2.2.13216.55049 is the preprint. Our bound is elementary and may overlap with prior techniques; no novelty claim. The full comparison is incomplete.

Decision: park after three passes, retaining verifier and derived screens. No complete proof, witness or award. Revisit on credible new structural or construction idea. No need to extend the same benchmark indefinitely.
