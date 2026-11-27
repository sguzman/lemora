use std::{collections::BTreeSet, env, process};

const MAX_PERIOD: u64 = 1_000_000;
const MAX_CLASSES: usize = 1000;

#[derive(Clone, Copy, Debug)]
struct Class { a: i64, m: u64 }

#[derive(Debug, PartialEq, Eq)]
enum Error { Empty, TooMany, InvalidModulus(u64), Even(u64), Duplicate(u64), Overflow, PeriodLimit(u64) }

#[derive(Debug, PartialEq, Eq)]
struct Report { period: u64, density_numerator: u128, covered: u64, first_uncovered: Option<u64> }

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 { (a,b) = (b,a%b); }
    a
}

fn verify(classes: &[Class], odd_only: bool, cap: u64) -> Result<Report, Error> {
    if classes.is_empty() { return Err(Error::Empty); }
    if classes.len() > MAX_CLASSES { return Err(Error::TooMany); }
    let mut seen = BTreeSet::new();
    let mut period = 1u64;
    for &Class { m, .. } in classes {
        if m <= 1 { return Err(Error::InvalidModulus(m)); }
        if odd_only && m % 2 == 0 { return Err(Error::Even(m)); }
        if !seen.insert(m) { return Err(Error::Duplicate(m)); }
        period = (period/gcd(period,m)).checked_mul(m).ok_or(Error::Overflow)?;
    }
    if period > cap || period > MAX_PERIOD { return Err(Error::PeriodLimit(period)); }
    // The density bound uses exact integer arithmetic, not floating point.
    let density_numerator = classes.iter().map(|c| u128::from(period/c.m)).sum();
    let mut covered = vec![false; period as usize];
    for &Class { a, m } in classes {
        let start = i128::from(a).rem_euclid(i128::from(m)) as usize;
        for x in (start..period as usize).step_by(m as usize) { covered[x] = true; }
    }
    Ok(Report { period, density_numerator,
        covered: covered.iter().filter(|&&x| x).count() as u64,
        first_uncovered: covered.iter().position(|&x| !x).map(|x| x as u64) })
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: lemora-covering a:m [a:m ...] (distinct odd moduli >1; period <=1000000)");
        process::exit(2);
    }
    let classes: Result<Vec<_>,_> = args.iter().map(|s| {
        let (a,m) = s.split_once(':').ok_or("expected a:m")?;
        Ok::<_, &str>(Class { a: a.parse().map_err(|_| "invalid residue")?,
                             m: m.parse().map_err(|_| "invalid modulus")? })
    }).collect();
    let classes = match classes { Ok(c) => c, Err(e) => { eprintln!("{e}"); process::exit(2); } };
    match verify(&classes, true, MAX_PERIOD) {
        Ok(report) => {
            println!("period={} density={}/{} covered={} first_uncovered={:?}",
                report.period, report.density_numerator, report.period, report.covered, report.first_uncovered);
            if report.first_uncovered.is_some() { process::exit(1); }
            println!("finite odd distinct covering verified computationally; independent and Lean checks still required");
        }
        Err(e) => { eprintln!("invalid or outside verifier budget: {e:?}"); process::exit(2); }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn c(a: i64, m: u64) -> Class { Class { a, m } }

    // Independent direct enumeration oracle; supplied period rather than LCM implementation.
    fn oracle(classes: &[Class], period: u64) -> (u64, Option<u64>) {
        let missing: Vec<_> = (0..period).filter(|&x| {
            !classes.iter().any(|c| (i128::from(x)-i128::from(c.a)).rem_euclid(i128::from(c.m)) == 0)
        }).collect();
        (period-missing.len() as u64, missing.first().copied())
    }
    #[test]
    fn known_distinct_even_cover_is_not_odd() {
        let classes = [c(0,2),c(0,3),c(1,4),c(5,6),c(7,12)];
        let r = verify(&classes,false,100).unwrap();
        assert_eq!((r.period,r.covered,r.first_uncovered),(12,12,None));
        assert_eq!(oracle(&classes,12),(12,None));
        assert_eq!(verify(&classes,true,100),Err(Error::Even(2)));
    }
    #[test]
    fn repeated_modulus_cover_rejected() {
        let classes = [c(0,3),c(1,3),c(2,3)];
        assert_eq!(oracle(&classes,3),(3,None));
        assert_eq!(verify(&classes,true,100),Err(Error::Duplicate(3)));
    }
    #[test]
    fn invalid_moduli_and_empty() {
        assert_eq!(verify(&[],true,100),Err(Error::Empty));
        for m in [0,1] { assert_eq!(verify(&[c(0,m)],true,100),Err(Error::InvalidModulus(m))); }
    }
    #[test]
    fn bounded_and_overflow_safe() {
        assert_eq!(verify(&[c(0,101),c(0,103)],true,100),Err(Error::PeriodLimit(10403)));
        assert_eq!(verify(&[c(0,u64::MAX),c(0,u64::MAX-2)],true,MAX_PERIOD),Err(Error::Overflow));
        assert_eq!(verify(&vec![c(0,3); MAX_CLASSES+1],true,100),Err(Error::TooMany));
    }
    #[test]
    fn exhaustive_small_oracle_comparison() {
        // All residue choices for distinct odd moduli 3,5,9, including negative representatives.
        for a in -3..0 { for b in 0..5 { for d in -9..0 {
            let classes = [c(a,3),c(b,5),c(d,9)];
            let r = verify(&classes,true,100).unwrap();
            assert_eq!(r.period,45);
            assert_eq!((r.covered,r.first_uncovered),oracle(&classes,45));
            assert_eq!(r.density_numerator,29);
            assert!(r.first_uncovered.is_some());
        }}}
    }
    #[test]
    fn density_at_least_one_not_sufficient() {
        let classes = [c(0,3),c(0,5),c(0,7),c(0,9),c(0,11),c(0,13),c(0,15),c(0,17)];
        let r = verify(&classes,true,MAX_PERIOD).unwrap();
        assert!(r.density_numerator >= u128::from(r.period));
        assert_eq!(r.first_uncovered,Some(1));
        assert_eq!((r.covered,r.first_uncovered),oracle(&classes,r.period));
    }
}

#[cfg(test)]
mod fiber_screen {
    fn divisors(n: u64) -> Vec<u64> {
        let mut ds = Vec::new();
        let mut d = 1;
        while d <= n/d {
            if n%d == 0 {
                if d > 1 { ds.push(d); }
                if n/d != d && n/d > 1 { ds.push(n/d); }
            }
            d += 1;
        }
        ds
    }
    fn primes(mut n: u64) -> Vec<u64> {
        let mut ps = Vec::new();
        let mut p = 2;
        while p <= n/p {
            if n%p == 0 {
                ps.push(p);
                while n%p == 0 { n /= p; }
            }
            p += 1;
        }
        if n > 1 { ps.push(n); }
        ps
    }
    // All moduli are distinct divisors of l. p is a prime divisor of l.
    // Select u uncovered points in each p-fiber; every p-divisible class
    // can cover at most min(u,l/m) of these selected points.
    fn fiber_certificate(l: u64, ds: &[u64], p: u64) -> (u64,u64) {
        let other: u64 = ds.iter().filter(|&&m| m%p != 0).map(|&m| l/(p*m)).sum();
        let u = (l/p).saturating_sub(other);
        let cap = ds.iter().filter(|&&m| m%p == 0).map(|&m| u.min(l/m)).sum();
        (cap,p*u)
    }
    #[test]
    fn density_pass_but_fiber_fails() {
        let l = 945;
        let ds = divisors(l);
        assert_eq!(ds.iter().map(|m| l/m).sum::<u64>(),975);
        assert_eq!(fiber_certificate(l,&ds,3),(507,594));
    }
    #[test]
    fn known_even_cover_not_rejected() {
        let ds = [2,3,4,6,12];
        for p in [2,3] {
            let (cap,required) = fiber_certificate(12,&ds,p);
            assert!(cap >= required);
        }
    }
    #[test]
    fn bounded_period_screen() {
        let (mut density_pass,mut rejected) = (0,0);
        for l in (45..=1_000_000).step_by(90) {
            let ds = divisors(l);
            if ds.iter().map(|m| l/m).sum::<u64>() < l { continue; }
            density_pass += 1;
            if primes(l).iter().any(|&p| {
                let (cap,required) = fiber_certificate(l,&ds,p);
                cap < required
            }) { rejected += 1; }
        }
        assert_eq!((density_pass,rejected),(1529,1312));
        println!("conditional 45-multiple sample: density_pass={density_pass} fiber_reject={rejected}");
    }
}

#[cfg(test)]
mod composite_screen {
    use super::gcd;
    fn divisors(n: u64) -> Vec<u64> {
        let mut out = Vec::new();
        for d in 1..=n {
            if d > n/d { break; }
            if n%d == 0 {
                if d>1 { out.push(d); }
                if n/d != d && n/d >1 { out.push(n/d); }
            }
        }
        out
    }
    fn cert(l:u64, ds:&[u64], q:u64) -> (u64,u64) {
        let u = (l/q).saturating_sub(ds.iter().filter(|&&m| gcd(m,q)==1).map(|&m| l/(m*q)).sum());
        let cap = ds.iter().map(|&m| (m,gcd(m,q))).filter(|&(_,g)| g>1)
            .map(|(m,g)| (q/g)*u.min(l/(m*(q/g)))).sum();
        (cap,q*u)
    }
    fn prime(n:u64)->bool { n>1 && (2..).take_while(|&d| d<=n/d).all(|d|n%d!=0) }
    #[test]
    fn composite_example() {
        assert_eq!(cert(10395,&divisors(10395),9),(5196,5238));
    }
    #[test]
    fn known_cover_passes_every_divisor() {
        for q in divisors(12) {
            let (a,b)=cert(12,&[2,3,4,6,12],q);
            assert!(a>=b);
        }
    }
    #[test]
    fn composite_benchmark() {
        let (mut prime_pass,mut all_pass)=(0,0);
        for l in (45..=1_000_000).step_by(90) {
            let ds=divisors(l);
            if ds.iter().map(|m| l/m).sum::<u64>()<l {continue;}
            let passes=|q| {let(a,b)=cert(l,&ds,q);a>=b};
            if !ds.iter().copied().filter(|&q| prime(q)).all(passes) {continue;}
            prime_pass+=1;
            if ds.iter().copied().all(passes) {all_pass+=1;}
        }
        assert_eq!((prime_pass,all_pass),(217,109));
    }
}
