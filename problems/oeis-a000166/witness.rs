//! Exact, bounded witness diagnostics for A000166.R1.H2.R4.H2.
//! No dependencies. No inference of universal coverage from a finite scan.
fn prime(q: u32) -> bool {
    q >= 2 && (2..).take_while(|d| *d <= q / *d).all(|d| q % d != 0)
}

fn table(q: u32) -> Vec<bool> {
    assert!(q > 2 && prime(q));
    let mut square = vec![false; q as usize];
    for x in 0..q {
        square[((u64::from(x) * u64::from(x)) % u64::from(q)) as usize] = true;
    }
    let mut a = 1i64;
    (0..q).map(|s| {
        if s != 0 { a = (1 - i64::from(s) * a).rem_euclid(i64::from(q)); }
        !square[a as usize]
    }).collect()
}

fn witness(n: u128, q: u32, nonresidue: &[bool]) -> Option<u128> {
    assert!(q > 2 && q % 2 == 1 && nonresidue.len() == q as usize);
    if n % 2 != 0 { return None; }
    let s = n % u128::from(q);
    let r = if s % 2 == 1 { s } else { s + u128::from(q) };
    (r < n && 2*r < n && nonresidue[s as usize]).then_some(r)
}

// Independently compute the original unsigned derangement recurrence modulo q,
// then test Euler's criterion, rather than using the signed-period table.
fn verify(n: u128, r: u128, q: u32) -> bool {
    if n % 2 != 0 || r % 2 != 1 || r >= n || r >= n-r ||
       q <= 2 || !prime(q) || (n-r) % u128::from(q) != 0 { return false; }
    // This is a bounded verifier for table-produced representatives (r < 2q).
    if r >= 2*u128::from(q) { return false; }
    let m = u128::from(q);
    let mut d = 1u128;
    for j in 1..=r {
        d = (j*d + if j%2 == 0 { 1 } else { m-1 }) % m;
    }
    let mut a = (m-d)%m;
    let mut k = (q-1)/2;
    let mut b = 1;
    while k > 0 {
        if k%2 == 1 { b = b*a%m; }
        a = a*a%m;
        k /= 2;
    }
    b == m-1
}

#[cfg(test)]
mod tests {
    use super::*;
    fn primes() -> Vec<u32> { (3..=71).filter(|&q| prime(q)).collect() }

    #[test]
    fn reproduce_complete_finite_interval() {
        let mut remaining: Vec<u128> = (10002..=100000).step_by(2).collect();
        let mut last = vec![];
        for q in primes() {
            let t = table(q);
            remaining.retain(|&n| {
                if let Some(r) = witness(n, q, &t) {
                    assert!(verify(n,r,q));
                    if q==71 { last.push(n); }
                    false
                } else { true }
            });
            if let Some(expected) = match q {
                7=>Some(20570), 19=>Some(4858), 31=>Some(932), _=>None
            } { assert_eq!(remaining.len(),expected); }
        }
        assert!(remaining.is_empty());
        assert_eq!(last,vec![36894,55066,69276,81586,81720]);
    }

    #[test]
    fn prime_product_escape_and_adaptive_witness() {
        let n = primes().into_iter().fold(2u128, |a,q| a*u128::from(q));
        assert_eq!(n,557940830126698960967415390);
        for q in primes() { assert_eq!(witness(n,q,&table(q)),None); }
        assert_eq!(witness(n,97,&table(97)),Some(167));
        assert!(verify(n,167,97));
    }

    #[test]
    fn crt_counts() {
        let (mut bad,mut period) = (1u128,1u128);
        for q in primes() {
            let t=table(q);
            bad*=t.iter().filter(|&&v|!v).count() as u128;
            period*=u128::from(q);
        }
        assert_eq!(bad,18842201704201075200000);
        assert_eq!(period,278970415063349480483707695);
        // Enumerate a smaller CRT period independently, including parity.
        let ps=[3,5,7,11];
        let ts:Vec<_>=ps.iter().map(|&q|table(q)).collect();
        let m=ps.iter().map(|&q|u128::from(q)).product::<u128>();
        let count=(0..m).filter(|&i| {
            let n=2*(m+i);
            ps.iter().zip(&ts).all(|(&q,t)|witness(n,q,t).is_none())
        }).count();
        assert_eq!(count,3*4*4*11);
    }

    #[test]
    fn least_odd_representative_matches_brute_force() {
        for q in (3..=31).filter(|&q|prime(q)) {
            let t=table(q);
            for n in (4u128..=200).step_by(2) {
                let brute=(1..n/2).step_by(2).any(|r| {
                    // Reduce to a least odd representative using periodicity only
                    // after checking the original direct unsigned recurrence.
                    if (n-r)%u128::from(q)!=0 { return false; }
                    let m=u128::from(q);
                    let mut d=1u128;
                    for j in 1..=r {d=(j*d+if j%2==0{1}else{m-1})%m;}
                    !(0..m).any(|x|x*x%m==(m-d)%m)
                });
                assert_eq!(witness(n,q,&t).is_some(),brute,"n={n} q={q}");
            }
        }
    }
}
