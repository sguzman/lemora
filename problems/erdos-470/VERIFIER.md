# Exact bounded weird-number verifier

2026-11-27. Infrastructure, not a new exclusion frontier.

Input strictly increasing (prime, positive exponent) factors. Trial
division proves primality with an explicit step cap; no probabilistic
acceptance. Checked u128 multiplication generates all positive
divisors, checks arithmetic, removes n and sums the remainder T.
Abundance iff T>n. Given abundance, subset sum n exists iff its
complement sums to T-n (equivalently sigma(n)-2n); search the smaller
target. A map of reachable sums stores one predecessor and divisor;
for each divisor snapshot previous sums so it cannot be used twice.
All sums up to target are considered, ignoring larger positive
divisors. Exhaustion yields Weird only after exact complete search.
Step, divisor and sum caps or overflow return Inconclusive.
A semiperfect result includes a subset summing to the chosen target,
which is a complement certificate if target=T-n. This code accepts
even inputs for validation, not as answers to #470(i).

Controls: known even weird 70, 836, 4030, 5830, 7192; odd abundant
pseudoperfect 945 and 1575; independent proper-divisor scan and
descending boolean subset DP for every n=1..2000; malformed factors,
overflow, primality and memory budgets. Small scan is a regression
only; not a new search below Fang's 10^21 frontier.
Lean scalar complement and small-excess arithmetic pending CI.
Full factorization/divisor enumeration and map invariant are not
formalized; trial division is unsuitable for very large prime
factors without stronger exact primality certificates.

Run: nix develop .#search -c cargo test --locked --release --manifest-path problems/erdos-470/search/Cargo.toml
Example: nix develop .#search -c cargo run --release --manifest-path problems/erdos-470/search/Cargo.toml -- 2:1 5:1 7:1
Next: full Fang algorithm audit and constructive or exclusion family.
