//! Exact bounded verification of a factored positive integer.
use std::collections::BTreeMap;
#[derive(Debug,PartialEq,Eq)]
enum Outcome {
    NotAbundant,
    Semiperfect { target:u128, subset:Vec<u128> },
    Weird,
    InvalidFactors,
    Inconclusive(&'static str),
}
#[derive(Clone,Copy)]
struct Budget { steps:u64, divisors:usize, sums:usize }
fn tick(b:&mut Budget)->bool {
    if b.steps==0 {false} else {b.steps-=1;true}
}
// Exact primality by trial division, deliberately bounded; no probable primes.
fn prime(p:u128,b:&mut Budget)->Option<bool>{
    if p<2{return Some(false);}
    if p%2==0{return Some(p==2);}
    let mut d=3;
    while d<=p/d{
        if !tick(b){return None;}
        if p%d==0{return Some(false);}
        d+=2;
    }
    Some(true)
}
fn verify(factors:&[(u128,u32)],mut b:Budget)->Outcome{
    let mut n=1u128;
    let mut divisors=vec![1u128];
    let mut prev=0;
    if b.divisors==0{return Outcome::Inconclusive("divisor cap");}
    for &(p,e) in factors{
        if p<=prev||e==0{return Outcome::InvalidFactors;}
        match prime(p,&mut b){
            Some(true)=>{},
            Some(false)=>return Outcome::InvalidFactors,
            None=>return Outcome::Inconclusive("primality budget"),
        }
        prev=p;
        let initial=divisors.len();
        let mut power=1u128;
        for _ in 0..e{
            if !tick(&mut b){return Outcome::Inconclusive("factor budget");}
            let Some(v)=power.checked_mul(p) else{return Outcome::Inconclusive("overflow");};
            power=v;
            for i in 0..initial{
                if divisors.len()>=b.divisors||!tick(&mut b){return Outcome::Inconclusive("divisor budget");}
                let Some(v)=divisors[i].checked_mul(power) else{return Outcome::Inconclusive("overflow");};
                divisors.push(v);
            }
        }
        let Some(v)=n.checked_mul(power) else{return Outcome::Inconclusive("overflow");};
        n=v;
    }
    divisors.sort_unstable();
    assert_eq!(divisors.pop(),Some(n));
    let Some(total)=divisors.iter().try_fold(0u128,|s,&d|s.checked_add(d)) else{return Outcome::Inconclusive("overflow");};
    if total<=n{return Outcome::NotAbundant;}
    let target=n.min(total-n);
    if b.sums==0{return Outcome::Inconclusive("sum cap");}
    // Each predecessor was present BEFORE the current divisor was added.
    // Snapshot keys prevents reuse of a divisor in a single iteration.
    let mut seen=BTreeMap::from([(0u128,(0u128,0u128))]);
    for d in divisors.into_iter().filter(|&d|d<=target).rev(){
        let prior:Vec<_>=seen.range(..=target-d).map(|(&s,_)|s).collect();
        for s in prior{
            if !tick(&mut b){return Outcome::Inconclusive("subset-sum budget");}
            let t=s+d;
            if seen.contains_key(&t){continue;}
            if seen.len()>=b.sums{return Outcome::Inconclusive("sum cap");}
            seen.insert(t,(s,d));
            if t==target{
                let mut subset=vec![];
                let mut cursor=t;
                while cursor!=0{
                    let &(before,value)=seen.get(&cursor).unwrap();
                    subset.push(value);
                    cursor=before;
                }
                return Outcome::Semiperfect{target,subset};
            }
        }
    }
    Outcome::Weird
}
fn main(){
    let args:Vec<_>=std::env::args().skip(1).collect();
    if args.is_empty(){
        eprintln!("usage: erdos-470-search PRIME:EXP [PRIME:EXP ...] (strictly increasing primes)");
        return;
    }
    let parsed:Option<Vec<(u128,u32)>>=args.iter().map(|s|{
        let (p,e)=s.split_once(':')?;
        Some((p.parse().ok()?,e.parse().ok()?))
    }).collect();
    match parsed{
        Some(f)=>println!("{:?}",verify(&f,Budget{steps:20_000_000,divisors:100_000,sums:500_000})),
        None=>eprintln!("invalid factor syntax"),
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    const B:Budget=Budget{steps:2_000_000,divisors:100_000,sums:100_000};
    fn factor(mut n:u128)->Vec<(u128,u32)>{
        let mut d=2;let mut f=vec![];
        while d<=n/d{
            let mut e=0;
            while n%d==0{n/=d;e+=1;}
            if e>0{f.push((d,e));}
            d+=1;
        }
        if n>1{f.push((n,1));}
        f
    }
    fn direct(n:usize)->(bool,bool){
        let ds:Vec<_>=(1..n).filter(|&d|n%d==0).collect();
        let abundant=ds.iter().sum::<usize>()>n;
        let mut reach=vec![false;n+1];reach[0]=true;
        for d in ds{for x in (d..=n).rev(){reach[x]|=reach[x-d];}}
        (abundant,reach[n])
    }
    #[test]
    fn known_weird(){
        for n in [70,836,4030,5830,7192]{
            assert_eq!(verify(&factor(n),B),Outcome::Weird,"{n}");
        }
    }
    #[test]
    fn known_controls(){
        for n in [1,3,6,28,49,315]{
            assert_eq!(verify(&factor(n),B),Outcome::NotAbundant,"{n}");
        }
        for n in [12,20,945,1575]{
            assert!(matches!(verify(&factor(n),B),Outcome::Semiperfect{..}),"{n}");
        }
    }
    #[test]
    fn all_small_independent(){
        for n in 1..=2000usize{
            let (abundant,semi)=direct(n);
            match verify(&factor(n as u128),B){
                Outcome::NotAbundant=>assert!(!abundant,"{n}"),
                Outcome::Weird=>assert!(abundant&&!semi,"{n}"),
                Outcome::Semiperfect{target,mut subset}=>{
                    assert!(abundant&&semi,"{n}");
                    let ds:u128=(1..n).filter(|&d|n%d==0).map(|x|x as u128).sum();
                    assert_eq!(target,(n as u128).min(ds-n as u128));
                    assert_eq!(subset.iter().sum::<u128>(),target);
                    subset.sort_unstable();
                    assert!(subset.windows(2).all(|w|w[0]<w[1]));
                    assert!(subset.iter().all(|&d|d>0&&d<n as u128&&n as u128%d==0));
                }
                other=>panic!("{n}: {other:?}"),
            }
        }
    }
    #[test]
    fn rejects_invalid_and_budget(){
        for f in [vec![(9,1)],vec![(3,0)],vec![(3,1),(2,1)],vec![(3,1),(3,1)]]{
            assert_eq!(verify(&f,B),Outcome::InvalidFactors);
        }
        assert!(matches!(verify(&[(1000000007,1)],Budget{steps:1,..B}),Outcome::Inconclusive(_)));
        assert!(matches!(verify(&[(2,128)],Budget{divisors:1000,..B}),Outcome::Inconclusive("overflow")));
        assert!(matches!(verify(&factor(70),Budget{divisors:1,..B}),Outcome::Inconclusive(_)));
        assert!(matches!(verify(&factor(70),Budget{sums:1,..B}),Outcome::Inconclusive(_)));
    }
}

#[cfg(test)]
mod prime_extension{
    use super::*;
    fn sums(ds:&[usize])->Vec<bool>{
        let mut out=vec![false;ds.iter().sum::<usize>()+1];
        out[0]=true;
        for &d in ds{for i in (d..out.len()).rev(){out[i]|=out[i-d];}}
        out
    }
    #[test]
    fn exact_prime_extension_controls(){
        let mut checked=0;
        for m in 2..=200usize{
            let ds:Vec<_>=(1..=m).filter(|&d|m%d==0).collect();
            let sigma:usize=ds.iter().sum();
            if sigma>=2*m{continue;}
            let d=2*m-sigma;
            let all=sums(&ds);
            let proper=sums(&ds[..ds.len()-1]);
            for q in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]{
                if m%q==0||d*q>=sigma{continue;}
                let a=sigma-d*q;
                let semi=(0..proper.len()).any(|b|proper[b]&&q*(d+b)<all.len()&&all[q*(d+b)]);
                if a<q{assert_eq!(semi,all[a]);}
                let n=m*q;
                let div:Vec<_>=(1..n).filter(|&x|n%x==0).collect();
                let mut reach=vec![false;n+1];reach[0]=true;
                for x in div{for i in (x..=n).rev(){reach[i]|=reach[i-x];}}
                assert_eq!(semi,reach[n]);
                checked+=1;
            }
        }
        assert!(checked>100);
    }
    #[test]
    fn inverse_gap_controls(){
        // Core 10 produces the known even weird number 70.
        let s=sums(&[1,2,5,10]);
        assert!(!s[4]);
        assert_eq!((18-4)/2,7);
        // Odd core 315 has gap 2, but deficiency 6 excludes that residue.
        let ds:Vec<_>=(1..=315).filter(|&d|315%d==0).collect();
        let sigma:usize=ds.iter().sum();
        assert_eq!(sigma,624);
        assert!(!sums(&ds)[2]);
        assert_ne!((sigma-2)%6,0);
    }
}

#[cfg(test)]
mod two_prime_extension {
    // Bounded exact positive-factor branch. Require both one-prime
    // extensions deficient; this is the branch relevant to primitive
    // abundant numbers. Synthetic controls only, not a frontier search.
    fn pairs(s:u64,d:u64,g:u64)->Vec<(u64,u64)>{
        let Some(k)=s.checked_mul(s+d).and_then(|x|x.checked_sub(d*g)) else{return vec![];};
        if k==0{return vec![];}
        let mut out=vec![];
        let mut u=1;
        while u<=k/u{
            if k%u==0{
                let v=k/u;
                if (u+s)%d==0&&(v+s)%d==0{
                    out.push(((u+s)/d,(v+s)/d));
                }
            }
            u+=1;
        }
        out
    }
    fn prime(p:u64)->bool{
        p>=2&&(2..).take_while(|&i|i<=p/i).all(|i|p%i!=0)
    }
    #[test]
    fn factor_identity_matches_bounded_pair_scan(){
        for m in 2..=100u64{
            let s:u64=(1..=m).filter(|&x|m%x==0).sum();
            if s>=2*m{continue;}
            let d=2*m-s;
            for g in 1..=20u64{
                let mut found=pairs(s,d,g);
                found.retain(|&(p,q)|p<q&&q<=100&&prime(p)&&prime(q)&&m%p!=0&&m%q!=0&&g<p);
                let mut direct=vec![];
                for p in 2..=100{
                    if !prime(p)||m%p==0||d*p<=s||g>=p{continue;}
                    for q in p+1..=100{
                        if !prime(q)||m%q==0{continue;}
                        if s*(p+1)*(q+1)==2*m*p*q+g{direct.push((p,q));}
                    }
                }
                found.sort_unstable();
                assert_eq!(found,direct,"m={m} g={g}");
            }
        }
    }
    #[test]
    fn excess_630_core(){
        let m=98595u64;
        let ds:Vec<_>=(1..=m).filter(|&d|m%d==0).collect();
        let s:u64=ds.iter().sum();
        assert_eq!(s,195936);
        assert_eq!(2*m-s,1254);
        let mut reach=[false;631];reach[0]=true;
        for d in ds.into_iter().filter(|&d|d<=630){
            for i in (d as usize..=630).rev(){reach[i]|=reach[i-d as usize];}
        }
        assert!(!reach[630]);
        // No two-prime multiplier with both primes >630.
        let k=s*(s+1254)-1254*630;
        assert!((1254*631-s).pow(2)>k);
        assert!(pairs(s,1254,630).iter().all(|&(p,_)|p<=630));
    }
}

#[cfg(test)]
mod inverse_prime_power {
    // Exact bounded trial division of the last-prime candidate integer.
    fn prime_factors(mut n:u64,mut budget:u64)->Option<Vec<u64>>{
        if n==0{return None;}
        let mut out=vec![];
        let mut p=2;
        while p<=n/p{
            if budget==0{return None;}
            budget-=1;
            if n%p==0{
                out.push(p);
                while n%p==0{n/=p;}
            }
            p+=1;
        }
        if n>1{out.push(n);}
        Some(out)
    }
    // Fixed u, sigma(u), positive constants a,b,c. Test candidate
    // prime-power using exact signed arithmetic. None on overflow.
    fn last_powers(a:u64,b:u64,c:u64,u:u64,s:u64)->Option<Vec<(u64,u32)>>{
        let z=a.checked_mul(s)?;
        let delta=z.abs_diff(c);
        let mut out=vec![];
        for p in prime_factors(delta,100_000)?{
            if u%p==0{continue;}
            let p128=i128::from(p);
            let coef=i128::from(z).checked_mul(p128)?
                .checked_sub(i128::from(b).checked_mul(i128::from(u))?.checked_mul(p128-1)?)?;
            let rhs=i128::from(z).checked_add(i128::from(c).checked_mul(p128-1)?)?;
            if coef<=0||rhs%coef!=0{continue;}
            let mut q=rhs/coef;
            let mut e=0;
            while q>1&&q%p128==0{q/=p128;e+=1;}
            if q==1&&e>0{out.push((p,e));}
        }
        Some(out)
    }
    #[test]
    fn inverse_last_power_controls(){
        // Even weird 70 from core 10, t=7.
        assert_eq!(last_powers(18,20,4,1,1),Some(vec![(7,1)]));
        // General synthetic equation: all u<=50 and bounded prime powers.
        for u in 1..=50u64{
            let s:u64=(1..=u).filter(|&d|u%d==0).sum();
            for p in [2u64,3,5,7,11,13]{
                if u%p==0{continue;}
                for e in 1..=4{
                    let pp=p.pow(e);
                    let sp=(0..=e).map(|i|p.pow(i)).sum::<u64>();
                    let a=2*u;
                    let b=s;
                    let c=a*s*sp-b*u*pp;
                    if a*s==c{continue;}
                    let v=last_powers(a,b,c,u,s).unwrap();
                    assert!(v.contains(&(p,e)),"u={u},p={p},e={e}");
                }
            }
        }
        assert_eq!(last_powers(1,1,1,1,1),None); // degenerate delta=0
        assert_eq!(prime_factors(91,0),None);
    }
    #[test]
    fn multiplier_residue_controls(){
        let residues:Vec<_>=(0..32656u64).filter(|&t|(313*t+1)%32656==0).collect();
        assert_eq!(residues.len(),1);
        let t=residues[0];
        assert_eq!(t%16,7);assert_eq!(t%13,12);assert_eq!(t%157,1);
        assert_eq!((313*t+1)%32656,0);
    }
}

#[cfg(test)]
mod finite_branch_controls {
    #[test]
    fn root_bounds(){
        assert_eq!(32865u64*5/209,786);
        assert_eq!(32865u64*7/209,1100);
        // For k<=4 even the first allowed prime is beyond the bound.
        assert!(32865u64*4<209*631);
    }
    #[test]
    fn exact_ratio_bounds(){
        // Check elementary inequalities for two selected bases and
        // bounded exponents using integer cross multiplication.
        for p in [3u128,5,7,11,13]{
            for q in [3u128,5,7,11,13]{
                if p==q{continue;}
                for e in 1..=5{for f in 1..=5{
                    let v=p.pow(e);let w=q.pow(f);
                    let sp=(0..=e).map(|i|p.pow(i)).sum::<u128>();
                    let sq=(0..=f).map(|i|q.pow(i)).sum::<u128>();
                    assert_eq!(sp*(p-1),p*v-1);
                    assert_eq!(sq*(q-1),q*w-1);
                    // Product deficit <= sum of deficits.
                    assert!((p*v-1)*(q*w-1)>=p*v*q*w-p*v-q*w);
                    let den=(p-1)*(q-1);
                    let num=p*q;
                    // Synthetic equation with C=1; for a positive target
                    // choose A=t, B=sigma(t)-1 so A*sigma-B*t=t.
                    let t=v*w;let sigma=sp*sq;
                    let a=t;let b=sigma-1;let c=t;
                    let gap=a*num-b*den;
                    // M=(R*(1/p+1/q)+C/A)/(R-B/A).
                    let bound_num=a*(p+q)+c*den;
                    assert!(v.min(w)*gap<=bound_num);
                }}
            }
        }
    }
}

#[cfg(test)]
mod base_search;

#[cfg(test)]
mod core_intervals{
    fn proper_sums(n:usize)->Vec<bool>{
        let ds:Vec<_>=(1..n).filter(|&d|n%d==0).collect();
        let mut a=vec![false;ds.iter().sum::<usize>()+1];
        a[0]=true;
        for d in ds{for i in (d..a.len()).rev(){a[i]|=a[i-d];}}
        a
    }
    fn property(a:&[bool])->bool{
        a.len()>=7&&a[3..a.len()-3].iter().all(|&x|x)
    }
    #[test]
    fn interval_propagation_controls(){
        let a=proper_sums(315);
        assert_eq!(a.len()-1,309);
        assert!(property(&a));
        for q in [107,109,113,127,131,137,139,149,151]{
            assert!(2*q<=309-5&&315<=(q+1)*309-5);
            let n=315*q;
            let b=proper_sums(n);
            assert_eq!(b.len()-1,315+(q+1)*309);
            assert!(property(&b));
            assert!(b.len()-1<n);
        }
        assert!(!proper_sums(98595)[630]);
    }
    #[test]
    fn boundary_gap_reduction_controls(){
        for m in (3..=199usize).step_by(2){
            let p=proper_sums(m);
            if !property(&p){continue;}
            let t=p.len()-1;
            if t+2>m{continue;}
            let d=m-t;
            for q in [5,7,11,13,17,19,23,29,31,37,41,43,47]{
                if m%q==0||m+t<=d*q{continue;}
                let g=m+t-d*q;
                if g>=q{continue;}
                if g>=3{assert!(g<=t-3&&p[g]);}
                assert_eq!(proper_sums(m*q)[g],g!=2);
            }
        }
        // Arithmetic implication, independent of whether m is a real core.
        for m in (3..=199usize).step_by(2){
            for d in 2..m{
                let t=m-d;
                for q in (5..=199usize).step_by(2){
                    if m+t<=d*q{continue;}
                    let g=m+t-d*q;
                    if g>=3&&g<q{assert!(g+3<=t);}
                }
            }
        }
    }
}
