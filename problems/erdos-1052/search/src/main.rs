use std::collections::BTreeMap;
#[derive(Debug,PartialEq,Eq)]
enum Outcome { Perfect, NotPerfect, Invalid, Inconclusive(&'static str) }
type Factors=Vec<(u128,u32)>;
fn tick(b:&mut u64)->Option<()> { *b=b.checked_sub(1)?;Some(()) }
fn prime(p:u128,b:&mut u64)->Option<bool>{
    if p<2{return Some(false)}
    if p%2==0{return Some(p==2)}
    let mut d=3;
    while d<=p/d{
        tick(b)?;
        if p%d==0{return Some(false)}
        d+=2;
    }
    Some(true)
}
fn factor(mut n:u128,b:&mut u64)->Option<Factors>{
    if n==0{return None}
    let mut out=vec![];let mut p=2;
    while p<=n/p{
        tick(b)?;
        let mut e=0;
        while n%p==0{tick(b)?;n/=p;e+=1;}
        if e>0{out.push((p,e))}
        p=if p==2{3}else{p+2};
    }
    if n>1{out.push((n,1))}
    Some(out)
}
fn components(f:&[(u128,u32)],b:&mut u64)->Result<Vec<u128>,Outcome>{
    let mut prev=0;let mut qs=vec![];
    for &(p,e) in f{
        if p<=prev||e==0{return Err(Outcome::Invalid)}
        match prime(p,b){
            Some(true)=>{},Some(false)=>return Err(Outcome::Invalid),
            None=>return Err(Outcome::Inconclusive("primality budget"))
        }
        let Some(q)=p.checked_pow(e) else{return Err(Outcome::Inconclusive("power overflow"))};
        qs.push(q);prev=p;
    }
    Ok(qs)
}
fn product_verify(f:&[(u128,u32)],mut b:u64)->Outcome{
    let qs=match components(f,&mut b){Ok(q)=>q,Err(e)=>return e};
    let Some(n)=qs.iter().try_fold(1u128,|a,&q|a.checked_mul(q)) else{return Outcome::Inconclusive("product overflow")};
    let Some(target)=n.checked_mul(2) else{return Outcome::Inconclusive("target overflow")};
    let Some(s)=qs.iter().try_fold(1u128,|a,&q|a.checked_mul(q.checked_add(1)?)) else{return Outcome::Inconclusive("sum overflow")};
    if s==target{Outcome::Perfect}else{Outcome::NotPerfect}
}
// Compare every prime valuation of both sides; no multiplication of components.
fn valuation_verify(f:&[(u128,u32)],mut b:u64)->Outcome{
    let qs=match components(f,&mut b){Ok(q)=>q,Err(e)=>return e};
    let mut balance:BTreeMap<u128,i64>=BTreeMap::from([(2,-1)]);
    for &(p,e) in f{*balance.entry(p).or_default()-=i64::from(e);}
    for q in qs{
        let Some(v)=q.checked_add(1) else{return Outcome::Inconclusive("successor overflow")};
        let Some(fs)=factor(v,&mut b) else{return Outcome::Inconclusive("factor budget")};
        for (p,e) in fs{*balance.entry(p).or_default()+=i64::from(e);}
    }
    if balance.values().all(|&v|v==0){Outcome::Perfect}else{Outcome::NotPerfect}
}
fn main(){
    let args:Vec<_>=std::env::args().skip(1).collect();
    if args.is_empty(){eprintln!("usage: erdos-1052-search PRIME:EXP ...");return;}
    let f:Option<Factors>=args.iter().map(|a|{let (p,e)=a.split_once(':')?;Some((p.parse().ok()?,e.parse().ok()?))}).collect();
    match f{Some(f)=>println!("product={:?} valuations={:?}",product_verify(&f,2_000_000),valuation_verify(&f,2_000_000)),None=>eprintln!("invalid factor syntax")}
}
#[cfg(test)]
mod tests{
    use super::*;
    fn gcd(mut a:u128,mut b:u128)->u128{while b!=0{let r=a%b;a=b;b=r;}a}
    fn direct(n:u128)->bool{
        (1..n).filter(|&d|n%d==0&&gcd(d,n/d)==1).sum::<u128>()==n
    }
    // Independently generate every ordinary divisor, then filter with
    // the original gcd definition (including the large fifth control).
    fn gcd_sum(f:&[(u128,u32)])->(u128,u128){
        let mut ds=vec![1u128];let mut n=1u128;
        for &(p,e) in f{
            let k=ds.len();
            for j in 1..=e{for i in 0..k{ds.push(ds[i]*p.pow(j));}}
            n*=p.pow(e);
        }
        let s=ds.into_iter().filter(|&d|d<n&&gcd(d,n/d)==1).sum();
        (n,s)
    }
    #[test]
    fn five_known(){
        for n in [6,60,90,87360,146361946186458562560000u128]{
            let f=factor(n,&mut 2_000_000).unwrap();
            assert_eq!(gcd_sum(&f),(n,n));
            assert_eq!(product_verify(&f,2_000_000),Outcome::Perfect);
            assert_eq!(valuation_verify(&f,2_000_000),Outcome::Perfect);
            let a=f[0].1;
            assert_eq!(f[0].0,2);
            assert_eq!(f[1..].iter().map(|&(p,e)|(p.pow(e)+1).trailing_zeros()).sum::<u32>(),a+1);
            assert!(f.len()-1<=a as usize+1);
        }
    }
    #[test]
    fn small_original_definition(){
        for n in 1..=2000{
            let f=factor(n,&mut 10_000).unwrap();
            let want=if direct(n){Outcome::Perfect}else{Outcome::NotPerfect};
            assert_eq!(product_verify(&f,10_000),want,"n={n}");
            assert_eq!(valuation_verify(&f,10_000),want,"n={n}");
        }
    }
    #[test]
    fn malformed_and_budgets(){
        for f in [vec![(9,1)],vec![(3,0)],vec![(3,1),(2,1)],vec![(2,1),(2,1)]]{
            assert_eq!(product_verify(&f,100),Outcome::Invalid);
            assert_eq!(valuation_verify(&f,100),Outcome::Invalid);
        }
        assert_eq!(product_verify(&[(2,128)],100),Outcome::Inconclusive("power overflow"));
        assert_eq!(product_verify(&[(2,127)],100),Outcome::Inconclusive("target overflow"));
        assert_eq!(product_verify(&[(1000000007,1)],1),Outcome::Inconclusive("primality budget"));
        assert_eq!(valuation_verify(&[(2,10)],0),Outcome::Inconclusive("factor budget"));
    }
}
