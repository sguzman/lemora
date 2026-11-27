use std::env;

// Exact divisor sieve, independent of the trial-division oracle.
fn sieve(limit: usize) -> Vec<u32> {
    let mut tau = vec![0; limit + 1];
    for d in 1..=limit {
        for m in (d..=limit).step_by(d) {
            tau[m] += 1;
        }
    }
    tau
}

fn scan(tau: &[u32], delta: u64) -> Vec<usize> {
    let mut best = 0u64;
    let mut hits = Vec::new();
    for n in 2..tau.len() {
        let m = n - 1;
        best = best.max(m as u64 + u64::from(tau[m]));
        if best <= n as u64 + 2 + delta {
            hits.push(n);
        }
    }
    hits
}

fn tau_trial(n: usize) -> u32 {
    assert!(n > 0);
    let mut d = 1;
    let mut count = 0;
    while d <= n / d {
        if n % d == 0 {
            count += if d == n / d { 1 } else { 2 };
        }
        d += 1;
    }
    count
}

fn oracle(n: usize, delta: u64) -> bool {
    (1..n).all(|k| u64::from(tau_trial(n-k)) <= k as u64 + 2 + delta)
}

fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(args.len(), 3, "usage: lemora-erdos647 LIMIT DELTA");
    let limit: usize = args[1].parse().expect("integer limit");
    let delta: u64 = args[2].parse().expect("integer delta");
    assert!((2..=10_000_000).contains(&limit), "bounded baseline only");
    assert!(delta <= 1000, "delta too large");
    let tau = sieve(limit);
    let hits = scan(&tau, delta);
    let beyond: Vec<_> = hits.iter().copied().filter(|&n| n > 24).collect();
    println!("limit={limit} delta={delta} candidates_above_24={} total_hits={}", beyond.len(), hits.len());
    if hits.len() <= 100 { println!("hits={hits:?}"); }
    if delta == 0 && limit >= 24 {
        assert_eq!(hits, [2,3,4,5,6,8,10,12,24], "unexpected hit: investigate, do not discard");
    }
    println!("finite computational benchmark only; not a proof of the open conjecture");
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn divisors_match_oracle() {
        let tau = sieve(5000);
        for m in 1..tau.len() { assert_eq!(tau[m], tau_trial(m), "m={m}"); }
    }
    #[test]
    fn exact_and_relaxed_thresholds_match_oracle() {
        let tau = sieve(500);
        for delta in [0, 1, 3, 6, 12] {
            let expected: Vec<_> = (2..tau.len()).filter(|&n| oracle(n, delta)).collect();
            assert_eq!(scan(&tau, delta), expected, "delta={delta}");
        }
    }
    #[test]
    fn known_small_candidates() {
        assert_eq!(scan(&sieve(100_000), 0), [2,3,4,5,6,8,10,12,24]);
    }
    #[test]
    fn witness_intervals_are_sound() {
        let tau = sieve(500);
        for m in 1..400 {
            for n in (m+1)..=(m + tau[m] as usize).saturating_sub(3) {
                assert!(!oracle(n, 0), "m={m}, n={n}");
            }
        }
    }
}
