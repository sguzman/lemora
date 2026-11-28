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

#[cfg(test)]
mod dependency {
    use super::*;
    #[test]
    fn exact_cuts_and_reachability(){
        for n in [6,60,90,87360,146361946186458562560000u128]{
            let f=factor(n,&mut 2_000_000).unwrap();
            let qs:Vec<_>=f.iter().map(|&(p,e)|p.pow(e)).collect();
            let rows:Vec<_>=qs.iter().map(|&q|factor(q+1,&mut 2_000_000).unwrap()).collect();
            let k=f.len();
            let full=(1usize<<k)-1;
            let mut reach=vec![0usize;k];
            for i in 0..k{
                reach[i]=1<<i;
                for &(p,_) in &rows[i]{
                    let j=f.iter().position(|&(b,_)|b==p).unwrap();
                    assert_ne!(i,j);
                    reach[i]|=1<<j;
                }
            }
            for j in 0..k{for i in 0..k{if reach[i]&(1<<j)!=0{reach[i]|=reach[j];}}}
            assert!(reach.iter().all(|&v|v==full));
            for mask in 1..full{
                let(mut incoming,mut outgoing,mut qprod,mut sprod)=(1u128,1u128,1u128,1u128);
                for i in 0..k{
                    let inside=mask&(1<<i)!=0;
                    if inside{qprod*=qs[i];sprod*=qs[i]+1;}
                    for &(p,e) in &rows[i]{
                        let j=f.iter().position(|&(b,_)|b==p).unwrap();
                        let target=mask&(1<<j)!=0;
                        if inside&&!target{outgoing*=p.pow(e);}
                        if !inside&&target{incoming*=p.pow(e);}
                    }
                }
                let extra=if mask&1!=0{2}else{1};
                assert!(incoming>1&&outgoing>1);
                assert_eq!(incoming*sprod,extra*outgoing*qprod);
                if extra==1{assert!(incoming<outgoing&&outgoing<2*incoming);}
                else{assert!(outgoing<incoming&&incoming<2*outgoing);}
            }
        }
    }
}

#[cfg(test)]
mod order_constraints {
    use super::*;
    fn order(p:u128,r:u128)->u128 {
        assert!(p%r!=0);
        let mut x=p%r;let mut k=1;
        while x!=1 {x=x*(p%r)%r;k+=1;assert!(k<r);}
        k
    }
    fn modular_power(p:u128,e:u32,r:u128)->u128{
        let mut x=1;for _ in 0..e{x=x*(p%r)%r;}x
    }
    #[test]
    fn exact_order_criterion(){
        let primes:Vec<_>=(3..=97).filter(|&p|prime(p,&mut 1000)==Some(true)).collect();
        for &p in &primes{for &r in &primes{
            if p==r{continue;}
            let o=order(p,r);
            for e in 1..=24{
                let yes=modular_power(p,e,r)==r-1;
                assert_eq!(yes,o%2==0&&(e as u128)%(o)==o/2);
                if yes{
                    assert_eq!(o.trailing_zeros(),e.trailing_zeros()+1);
                    assert!(r.trailing_zeros()==0);
                    assert!((r-1).trailing_zeros()>e.trailing_zeros());
                }
            }
        }}
    }
    #[test]
    fn invalid_closure_controls(){
        // Odd r | p-1 does not imply r | p^e+1.
        assert_eq!((7u128-1)%3,0);
        for e in 1..=20{assert_eq!(modular_power(7,e,3),1);}
        // Increasing an exponent does not preserve outgoing valuations.
        assert_eq!((3u128+1).trailing_zeros(),2);
        assert_eq!((3u128.pow(2)+1).trailing_zeros(),1);
        assert_eq!((5u128+1)%3,0);
        assert_ne!((5u128.pow(2)+1)%3,0);
        // n=90 is a real solution with e_3=2, not e_3=1.
        assert_eq!(product_verify(&[(2,1),(3,2),(5,1)],1000),Outcome::Perfect);
    }
    #[test]
    fn known_edge_order_constraints(){
        for n in [6,60,90,87360,146361946186458562560000u128]{
            let fs=factor(n,&mut 2_000_000).unwrap();
            for &(p,e) in &fs{
                for (r,_) in factor(p.pow(e)+1,&mut 2_000_000).unwrap(){
                    if r==2{continue;}
                    let o=order(p,r);
                    assert_eq!(o.trailing_zeros(),e.trailing_zeros()+1);
                    assert_eq!((e as u128)%o,o/2);
                }
            }
        }
    }
}

#[cfg(test)]
mod exponent_domains {
    fn gcd(mut a:u64,mut b:u64)->u64{while b!=0{let c=a%b;a=b;b=c;}a}
    // Required divisibilities by odd prime powers, encoded by orders.
    // None means incompatible; zero or overflow is an explicit error.
    fn combine(orders:&[u64])->Result<Option<u64>,&'static str>{
        if orders.is_empty(){return Err("unconstrained domain");}
        if orders.contains(&0){return Err("zero order");}
        let v=orders[0].trailing_zeros();
        if v==0||orders.iter().any(|o|o.trailing_zeros()!=v){return Ok(None);}
        let mut l=1u64;
        for &o in orders{l=(l/gcd(l,o)).checked_mul(o).ok_or("overflow")?;}
        Ok(Some(l/2))
    }
    fn order(p:u64,m:u64)->u64{
        assert_eq!(gcd(p,m),1);
        let mut x=p%m;let mut o=1;
        while x!=1{x=x*(p%m)%m;o+=1;assert!(o<m);}
        o
    }
    fn pow(p:u64,e:u64,m:u64)->u64{
        let mut x=1;for _ in 0..e{x=x*(p%m)%m;}x
    }
    #[test]
    fn combined_orders_exhaustive(){
        for a in 1..=40{for b in 1..=40{
            let d=combine(&[a,b]).unwrap();
            for e in 1..=1600{
                let expected=a%2==0&&b%2==0&&e%a==a/2&&e%b==b/2;
                assert_eq!(expected,d.is_some_and(|h|e%h==0&&(e/h)%2==1));
            }
        }}
        assert_eq!(combine(&[2,6,10]),Ok(Some(15)));
        assert_eq!(combine(&[2,4]),Ok(None));
        assert_eq!(combine(&[u64::MAX-1,10]),Err("overflow"));
    }
    #[test]
    fn prime_power_targets(){
        for p in [2,3,5,7,11,13,17,19]{
            for r in [3u64,5,7,11,13,17,19]{
                if p==r{continue;}
                for h in 1..=3{
                    let m=r.pow(h);
                    let o=order(p,m);
                    let d=combine(&[o]).unwrap();
                    for e in 1..=100{
                        assert_eq!(pow(p,e,m)==m-1,d.is_some_and(|v|e%v==0&&(e/v)%2==1));
                    }
                }
            }
        }
    }
    #[test]
    fn forced_successor_divides(){
        for p in 2..=9u128{for d in 1..=5u32{for t in [1,3,5,7]{
            assert_eq!((p.pow(d*t)+1)%(p.pow(d)+1),0);
        }}}
    }
}

#[cfg(test)]
mod safe_support{
    use super::*;
    // Fixed support, a specified lower valuation bound on exponents.
    // Return a necessary set of possible v2(e), not exact exponents.
    fn classes(p:u128,others:&[u128],slack:u32)->Vec<u32>{
        let mut out=vec![];
        // Odd exponent: exact v2(p+1) charge, but p+1 could be
        // a power of two so no odd outgoing target is required.
        if (p+1).trailing_zeros()-1<=slack{out.push(0);}
        // Positive even exponent has an odd target r (successor
        // is 2 mod 8 and >2), hence v2(e)<v2(r-1).
        let max=others.iter().filter(|&&r|r!=p&&r>2)
            .map(|&r|(r-1).trailing_zeros()).max().unwrap_or(0);
        for j in 1..max{out.push(j);}
        out
    }
    #[test]
    fn known_support_classes(){
        for n in [6,60,90,87360,146361946186458562560000u128]{
            let f=factor(n,&mut 2_000_000).unwrap();
            let ps:Vec<_>=f[1..].iter().map(|&(p,_)|p).collect();
            let slack=f[0].1+1-ps.len() as u32;
            for &(p,e) in &f[1..]{
                assert!(classes(p,&ps,slack).contains(&e.trailing_zeros()));
            }
        }
    }
    #[test]
    fn saturated_support_obstructions(){
        assert!(classes(3,&[3,7,11],0).is_empty());
        assert_eq!(classes(3,&[3,5,7],0),vec![1]);
        assert_eq!(classes(3,&[3,17],0),vec![1,2,3]);
        assert_eq!(classes(3,&[3,17],1),vec![0,1,2,3]);
        // Saturation in the first example does not force e=2
        // when the possible class is v2(e)=2 or 3.
        assert_ne!((3u128.pow(4)+1)%(3u128.pow(2)+1),0);
    }
    #[test]
    fn even_exponent_support_controls(){
        for p in [3u128,5,7,11,13,17,19,23,29,31]{
            for e in [2u32,4,6,8]{
                let qs=factor(p.pow(e)+1,&mut 2_000_000).unwrap();
                let targets:Vec<_>=qs.iter().filter(|&&(r,_)|r>2).map(|&(r,_)|r).collect();
                assert!(!targets.is_empty());
                assert!(targets.iter().all(|&r|(r-1).trailing_zeros()>e.trailing_zeros()));
            }
        }
    }
}

#[cfg(test)]
mod budget_abundance {
    use super::*;
    type Rat=(u128,u128);
    fn mul(a:Rat,b:Rat)->Option<Rat>{Some((a.0.checked_mul(b.0)?,a.1.checked_mul(b.1)?))}
    fn gt(a:Rat,b:Rat)->Option<bool>{Some(a.0.checked_mul(b.1)?>b.0.checked_mul(a.1)?)}
    // DP by exact additional 2-adic budget. None inside the vector
    // denotes an unreachable cost; outer None denotes overflow.
    fn bound(ps:&[u128],b:usize)->Option<Option<Rat>>{
        if b>1024{return None;}
        let mut dp=vec![None;b+1];dp[0]=Some((1,1));
        for &p in ps{
            let p2=p.checked_mul(p)?;
            let choices=[(0,(p2.checked_add(1)?,p2)),
                ((p.checked_add(1)?.trailing_zeros()-1) as usize,(p+1,p))];
            let mut next=vec![None;b+1];
            for (i,v) in dp.into_iter().enumerate(){
                if let Some(v)=v{for &(cost,ratio) in &choices{
                    if i+cost>b{continue;}
                    let x=mul(v,ratio)?;
                    let slot=&mut next[i+cost];
                    if match *slot{None=>true,Some(y)=>gt(x,y)?}{*slot=Some(x);}
                }}
            }
            dp=next;
        }
        Some(dp[b])
    }
    fn possible(ps:&[u128],a:u32)->Option<bool>{
        if ps.len()>a as usize+1{return Some(false);}
        let two=2u128.checked_pow(a)?;
        let target=(two.checked_mul(2)?,two.checked_add(1)?);
        let b=a as usize+1-ps.len();
        Some(match bound(ps,b)?{None=>false,Some(u)=>!gt(target,u)?})
    }
    #[test]
    fn known_abundance_budget_controls(){
        for n in [6,60,90,87360,146361946186458562560000u128]{
            let f=factor(n,&mut 2_000_000).unwrap();
            let ps:Vec<_>=f[1..].iter().map(|&(p,_)|p).collect();
            // Larger ratios may overflow raw cross-products; this must
            // be inconclusive rather than an exclusion.
            assert_ne!(possible(&ps,f[0].1),Some(false));
        }
        assert_eq!(possible(&[3,13],1),Some(false));
        assert_eq!(possible(&[3,5],1),Some(true));
        assert_eq!(possible(&[3,5],2),Some(true));
    }
    #[test]
    fn support_sweep_exact(){
        let ps=[3u128,5,7,11,13,17,19,23,29,31,37,41,43];
        let(mut total,mut naive_pass,mut extra_reject)=(0,0,0);
        for mask in 0usize..(1<<ps.len()){
            let p:Vec<_>=ps.iter().enumerate().filter(|&(i,_)|mask&(1<<i)!=0).map(|(_,p)|*p).collect();
            let k=p.len();
            if !(2..=5).contains(&k){continue;}
            let naive=p.iter().try_fold((1,1),|r,&q|mul(r,(q+1,q))).unwrap();
            for a in (k-1)..=(k+3){
                total+=1;
                let two=1u128<<a;
                if gt((2*two,two+1),naive).unwrap(){continue;}
                naive_pass+=1;
                if !possible(&p,a as u32).unwrap(){extra_reject+=1;}
            }
        }
        println!("support sweep total={total} naive_pass={naive_pass} exact_budget_extra_reject={extra_reject}");
        assert_eq!(total,11830);
        assert!(extra_reject>=235);
    }
}

#[cfg(test)]
mod squarefree_forest{
    use super::*;
    use std::collections::BTreeSet;
    // All nonsquarefree odd components and the even component must
    // be fixed. The remaining odd prime powers have exponent one.
    // Ok(None) rejects the proposed exceptional components.
    // Err means inconclusive or malformed input, never exclusion.
    fn reconstruct(f:&[(u128,u32)],mut budget:u64,cap:usize)->Result<Option<Factors>,&'static str>{
        if f.first().map_or(true,|&(p,e)|p!=2||e==0) ||
            f.iter().skip(1).any(|&(p,e)|p==2||e<2){return Err("invalid exceptional input");}
        let qs=components(f,&mut budget).map_err(|_|"invalid or budgeted exceptional input")?;
        if f.len()>cap{return Err("support cap");}
        let mut expected:BTreeMap<u128,u32>=f.iter().copied().collect();
        let Some(target2)=expected[&2].checked_add(1) else{return Err("exponent overflow");};
        let mut received:BTreeMap<u128,u32>=BTreeMap::new();
        let mut pending:Vec<u128>=qs;
        let mut seen=BTreeSet::new();
        while let Some(q)=pending.pop(){
            if !seen.insert(q){return Err("duplicate component invariant");}
            let fs=factor(q.checked_add(1).ok_or("successor overflow")?,&mut budget).ok_or("factor budget")?;
            for (p,v) in fs{
                if !expected.contains_key(&p){
                    if expected.len()>=cap{return Err("support cap");}
                    expected.insert(p,1);
                    pending.push(p);
                }
                let value=received.entry(p).or_default();
                *value=value.checked_add(v).ok_or("valuation overflow")?;
                let target=if p==2{target2}else{expected[&p]};
                if *value>target{return Ok(None);}
            }
        }
        if expected.iter().any(|(&p,&e)|received.get(&p).copied().unwrap_or(0)!=if p==2{target2}else{e}){return Ok(None);}
        Ok(Some(expected.into_iter().collect()))
    }
    #[test]
    fn known_reconstruction(){
        for n in [6,60,90,87360,146361946186458562560000u128]{
            let f=factor(n,&mut 2_000_000).unwrap();
            let exceptional:Vec<_>=f.iter().copied().filter(|&(p,e)|p==2||e>1).collect();
            assert_eq!(reconstruct(&exceptional,2_000_000,128),Ok(Some(f)));
        }
        assert_eq!(reconstruct(&[(2,3)],1000,128),Ok(None));
        assert_eq!(reconstruct(&[(2,1),(3,1)],1000,128),Err("invalid exceptional input"));
        assert_eq!(reconstruct(&[(2,1)],1000,1),Err("support cap"));
    }
    #[test]
    fn squarefree_unique_parent(){
        for n in [6,60,90,87360,146361946186458562560000u128]{
            let f=factor(n,&mut 2_000_000).unwrap();
            let mut roots=1u128;
            let mut count=0;
            for &(p,e) in &f{
                if p==2||e!=1{continue;}
                count+=1;
                let parents:Vec<_>=f.iter().copied().filter(|&(q,h)|(q.pow(h)+1)%p==0).collect();
                assert_eq!(parents.len(),1);
                let (q,h)=parents[0];
                assert_ne!((q.pow(h)+1)%(p*p),0);
                if q==2||h>1{roots*=p;}else{assert!(q>p);}
            }
            assert!((1u128<<count)<2*roots);
        }
    }
}

#[cfg(test)]
mod exceptional_basins {
    use super::*;
    #[test]
    fn compressed_exact_balance(){
        for n in [6,60,90,87360,146361946186458562560000u128]{
            let f=factor(n,&mut 2_000_000).unwrap();
            let k=f.len();
            let qs:Vec<_>=f.iter().map(|&(p,e)|p.pow(e)).collect();
            let exceptional:Vec<_>=(0..k).filter(|&i|i==0||f[i].1>1).collect();
            let mut m=vec![1u128;k];
            for i in 0..k{
                let mut root=i;
                let mut steps=0;
                while !exceptional.contains(&root){
                    let p=f[root].0;
                    let parents:Vec<_>=(0..k).filter(|&j|(qs[j]+1)%p==0).collect();
                    assert_eq!(parents.len(),1);
                    root=parents[0];steps+=1;assert!(steps<k);
                }
                m[root]*=qs[i]+1;
            }
            for i in 0..k{
                if exceptional.contains(&i){continue;}
                let mut root=i;
                while !exceptional.contains(&root){
                    root=(0..k).find(|&j|(qs[j]+1)%f[root].0==0).unwrap();
                }
                assert_eq!(m[root]%f[i].0,0);
                m[root]/=f[i].0;
            }
            let(mut product,mut core)=(1u128,1u128);
            for &i in &exceptional{
                assert!(qs[i]<m[i]);
                if exceptional.len()>1{
                    assert!(m[i]<2*qs[i]);
                    assert_ne!(m[i]%qs[i],0);
                    if i==0{assert!(m[i].trailing_zeros()<f[i].1);}
                }
                product*=m[i];core*=qs[i];
                let factors=factor(m[i],&mut 2_000_000).unwrap();
                assert!(factors.iter().all(|&(p,_)|exceptional.iter().any(|&j|f[j].0==p)));
            }
            assert_eq!(product,2*core);
        }
    }
}
