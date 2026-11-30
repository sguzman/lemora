#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum Error { Budget, InvalidPrime }
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub struct Witness { pub a:u32,pub b:u32,pub c:u32,pub d:u32,pub x:u64,pub y:u64 }
fn tick(b:&mut u64)->Result<(),Error>{if *b==0{Err(Error::Budget)}else{*b-=1;Ok(())}}
pub fn isqrt(n:u64)->u64{
    let(mut lo,mut hi)=(0u64,1u64<<32);
    while hi-lo>1{let mid=lo+(hi-lo)/2;if mid as u128*mid as u128<=n as u128{lo=mid;}else{hi=mid;}}lo
}
fn smooth(limit:u64,p:u64)->Vec<(u64,u32,u32)>{
    let mut out=Vec::new();let(mut x,mut a)=(1u64,0);
    while x<=limit{let(mut y,mut b)=(x,0);while y<=limit{
        out.push((y,a,b));if y>limit/p{break;}y*=p;b+=1;
    }if x>limit/2{break;}x*=2;a+=1;}
    out.sort_unstable();out
}
/// Exact decision using trial division; each trial and division is budgeted.
pub fn two_square(mut n:u64,budget:&mut u64)->Result<bool,Error>{
    if n==0{return Ok(true);}
    let mut p=2u64;
    while p<=n/p {
        tick(budget)?;let mut odd=false;
        while n%p==0{tick(budget)?;n/=p;odd=!odd;}
        if p%4==3&&odd{return Ok(false);}
        p=if p==2{3}else{p+2};
    }
    Ok(n%4!=3)
}
fn two_square_witness(n:u64,budget:&mut u64)->Result<Option<(u64,u64)>,Error>{
    let(mut x,mut y)=(0,isqrt(n));
    while x<=y{
        tick(budget)?;
        let s=x as u128*x as u128+y as u128*y as u128;
        match s.cmp(&(n as u128)){
            std::cmp::Ordering::Equal=>return Ok(Some((x,y))),
            std::cmp::Ordering::Less=>x+=1,
            std::cmp::Ordering::Greater=>{if y==0{break;}y-=1;}
        }
    }Ok(None)
}
fn root(a:u32,b:u32,p:u64)->Option<u64>{2u64.checked_pow(a)?.checked_mul(p.checked_pow(b)?)}
pub fn verify(n:u64,w:Witness)->bool{
    let Some(u)=root(w.a,w.b,3) else{return false;};
    let Some(v)=root(w.c,w.d,5) else{return false;};
    let mut left=n as u128;
    for z in [u,v,w.x,w.y]{
        let q=z as u128*z as u128;if q>left{return false;}left-=q;
    }left==0
}
/// None means every feasible pair was checked; budget exhaustion is an error.
pub fn represent(n:u64,budget:&mut u64)->Result<Option<Witness>,Error>{
    let l=isqrt(n);let u=smooth(l,3);let v=smooth(l,5);
    for &(r,a,b) in &u{for &(s,c,d) in &v{
        tick(budget)?;
        let left=n-r*r;if s*s>left{break;}
        let m=left-s*s;
        if two_square(m,budget)? {
            if let Some((x,y))=two_square_witness(m,budget)?{return Ok(Some(Witness{a,b,c,d,x,y}));}
            unreachable!("exact two-square criterion and witness search disagree")
        }
    }}Ok(None)
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]fn sqrt_edges(){for n in [0,1,2,3,4,15,16,17,u64::MAX]{
        let r=isqrt(n) as u128;assert!(r*r<=n as u128&&(r+1)*(r+1)>n as u128);
    }}
    #[test]fn criterion_vs_direct(){
        for n in 0..=10000u64{
            let direct=(0..=isqrt(n)).any(|x|{let y=isqrt(n-x*x);x*x+y*y==n});
            assert_eq!(two_square(n,&mut 100000).unwrap(),direct);
        }
    }
    #[test]fn complete_small_oracle(){
        for n in 0..=1000u64{
            let mut direct=false;
            for u in 1..=isqrt(n){let mut r=u;while r%2==0{r/=2;}while r%3==0{r/=3;}if r!=1{continue;}
                for v in 1..=isqrt(n-u*u){let mut s=v;while s%2==0{s/=2;}while s%5==0{s/=5;}if s!=1{continue;}
                    let m=n-u*u-v*v;
                    if (0..=isqrt(m)).any(|x|{let y=isqrt(m-x*x);x*x+y*y==m}){direct=true;}
                }
            }
            let w=represent(n,&mut 1_000_000).unwrap();
            assert_eq!(w.is_some(),direct);assert_eq!(direct,n>1);
            if let Some(w)=w{assert!(verify(n,w));}
        }
    }
    #[test]fn budget_and_witness_safety(){
        assert_eq!(represent(100,&mut 0),Err(Error::Budget));
        assert!(!verify(1,Witness{a:100,b:0,c:0,d:0,x:0,y:0}));
        assert!(!verify(u64::MAX,Witness{a:0,b:0,c:0,d:0,x:u64::MAX,y:u64::MAX}));
    }
}

/// Exact finite residue closure. Limit is explicit to keep memory and work bounded.
pub fn local_cover(modulus:usize)->Option<Vec<bool>>{
    if !(1..=5000).contains(&modulus){return None;}
    fn orbit(m:usize,a:usize,b:usize)->Vec<usize>{
        let mut seen=vec![false;m];let mut q=vec![1%m];seen[1%m]=true;
        let mut i=0;
        while i<q.len(){let x=q[i];i+=1;
            for g in [a,b]{let y=x*g%m;if !seen[y]{seen[y]=true;q.push(y);}}
        }q
    }
    let m=modulus;let u=orbit(m,4,9);let v=orbit(m,4,25);
    let mut sq=vec![false;m];for x in 0..m{sq[x*x%m]=true;}
    let s:Vec<_>=(0..m).filter(|&x|sq[x]).collect();
    let mut two=vec![false;m];
    for &x in &s{for &y in &s{two[(x+y)%m]=true;}}
    let t:Vec<_>=(0..m).filter(|&x|two[x]).collect();
    let mut shifts=vec![false;m];for &x in &u{for &y in &v{shifts[(x+y)%m]=true;}}
    let mut out=vec![false;m];let mut remaining=m;
    for x in 0..m{if !shifts[x]{continue;}
        for &y in &t{let z=(x+y)%m;if !out[z]{out[z]=true;remaining-=1;}}
        if remaining==0{break;}
    }Some(out)
}
#[cfg(test)]
mod arithmetic_tests{
    use super::*;
    #[test]
    fn local_coverage_diagnostic(){
        for m in [8,16,32,64,128,9,27,81,25,49,121,343,72,3600,3528,3087,4356,2156,2200]{
            assert!(local_cover(m).unwrap().iter().all(|&x|x),"modulus {m}");
        }
        assert!(local_cover(0).is_none());assert!(local_cover(5001).is_none());
    }
    #[test]
    fn small_local_oracle_against_power_enumeration(){
        fn powers(b:usize,m:usize)->Vec<usize>{
            let mut a=Vec::new();let mut x=1%m;
            while !a.contains(&x){a.push(x);x=x*b%m;}a
        }
        for m in 1..=35{
            let mut u=vec![false;m];let mut v=vec![false;m];
            let a=powers(4,m);
            for &x in &a{for y in powers(9,m){u[x*y%m]=true;}for y in powers(25,m){v[x*y%m]=true;}}
            let mut out=vec![false;m];
            for i in 0..m{if !u[i]{continue;}for j in 0..m{if !v[j]{continue;}
                for x in 0..m{for y in 0..m{out[(i+j+x*x+y*y)%m]=true;}}
            }}
            assert_eq!(local_cover(m),Some(out));
        }
    }
    #[test]
    fn finite_menu_crt_certificate(){
        let shifts=[2u64,5,8,10];let primes=[3u64,7,11,19];
        let mut n=1;let mut modulus=4;
        for (&s,&p) in shifts.iter().zip(&primes){
            let q=p*p;let r=(s+p)%q;
            let t=(0..q).find(|&t|(n+t*modulus)%q==r).unwrap();
            n+=t*modulus;modulus*=q;
        }
        if n<=10{n+=modulus;}
        assert_eq!(n%4,1);
        for (&s,&p) in shifts.iter().zip(&primes){
            assert_eq!((n-s)%(p*p),p);
            assert!(!two_square(n-s,&mut 1_000_000).unwrap());
        }
    }
}

#[cfg(test)]
mod simultaneous_tests {
    fn powmod(mut a:u64,mut n:u64,m:u64)->u64{
        let mut r=1%m;a%=m;while n>0{
            if n%2==1{r=(r as u128*a as u128%m as u128) as u64;}
            a=(a as u128*a as u128%m as u128) as u64;n/=2;
        }r
    }
    fn prime(p:u64)->bool{p>=2&&(2..=super::isqrt(p)).all(|d|p%d!=0)}
    #[test]
    fn simultaneous_wieferich_screen(){
        for p in (7..=100000u64).step_by(4).filter(|&p|prime(p)){
            assert!(powmod(3,p-1,p*p)!=1||powmod(5,p-1,p*p)!=1,"exception {p}");
        }
    }
    #[test]
    fn principal_unit_lifting(){
        for p in [3u64,7,11,19,23,31]{
            let base=[9,25].into_iter().find(|&b|b%p!=0&&powmod(b,p-1,p*p)!=1).unwrap();
            for e in 2..=3 {
                let m=p.pow(e);let q=powmod(base,8*(p-1),m);
                let mut seen=vec![false;m as usize];let mut r=1;
                for _ in 0..p.pow(e-1){assert_eq!(r%p,1);assert!(!seen[r as usize]);seen[r as usize]=true;r=r*q%m;}
                assert_eq!(r,1);
                for x in 0..m{assert_eq!(seen[x as usize],x%p==1);}
            }
        }
    }
}

#[cfg(test)]
mod third_base_tests {
    fn powmod(mut a:u64,mut n:u64,m:u64)->u64{
        let mut r=1%m;a%=m;while n>0{
            if n%2==1{r=(r as u128*a as u128%m as u128) as u64;}
            a=(a as u128*a as u128%m as u128) as u64;n/=2;
        }r
    }
    fn gcd(mut a:u64,mut b:u64)->u64{while b!=0{let r=a%b;a=b;b=r;}a}
    #[test]
    fn flexible_two_adic_patterns(){
        for h in 3..=8 {
            let m=1u64<<h;let mut two=vec![false;m as usize];
            for x in 0..m{for y in 0..m{two[((x*x+y*y)%m) as usize]=true;}}
            for r in 1..m {
                if r%4==0{continue;}
                if r%8==7 {
                    for z in [0u64,1,4]{assert!(!two[((r+m-z)%m) as usize]);}
                    assert!(two[((r+m-2)%m) as usize]);
                }else{
                    let fixed=if r%4==1{0}else{1};
                    assert!(two[((r+m-fixed)%m) as usize]);
                }
            }
        }
    }
    #[test]
    fn canonical_exponent_period(){
        for m in 2..=200u64 {
            let phi=(1..=m).filter(|&x|gcd(x,m)==1).count() as u64;
            for base in [4u64,9,25]{
                let p=if base==4{2}else if base==9{3}else{5};
                let(mut t,mut n)=(0,m);while n%p==0{n/=p;t+=1;}
                for e in 0..=500{
                    let f=if e<t{e}else{t+(e-t)%phi};
                    assert!(f<=t+phi-1);
                    assert_eq!(powmod(base,e,m),powmod(base,f,m));
                }
            }
        }
    }
}

#[cfg(test)]
mod short_exponent_tests {
    #[test]
    fn primitive_seven_patterns(){
        for a in 0..=6u32{for c in 0..=6u32{
            let u=4u64.pow(a)%8;let v=4u64.pow(c)%8;
            let feasible=(0..8u64).any(|x|(0..8u64).any(|y|(u+v+x*x+y*y)%8==7));
            assert_eq!(feasible,matches!((a,c),(0,0)|(1,0)|(0,1)));
        }}
    }
    #[test]
    fn short_window_order_bound(){
        for p in [7usize,11,19,23,31,43]{
            let order=|base:usize|{
                let mut z=base%p;let mut h=1;
                while z!=1{z=z*base%p;h+=1;}h
            };
            let (r,s)=(order(9),order(25));
            for l in [1usize,2,5,12,24]{
                let bound=l*((l+r-1)/r).min((l+s-1)/s);
                for a in 0..=1{for c in 0..=1{
                    let mut hist=vec![0usize;p];
                    let mut u=4usize.pow(a)%p;
                    for _ in 0..l{
                        let mut v=4usize.pow(c)%p;
                        for _ in 0..l{hist[(u+v)%p]+=1;v=v*25%p;}
                        u=u*9%p;
                    }
                    assert!(hist.iter().all(|&n|n<=bound));
                }}
            }
        }
    }
}

#[cfg(test)]
mod adaptive_similarity_tests {
    fn smooth(mut n:i64,p:i64)->bool{
        n=n.abs();if n==0{return false;}
        while n%2==0{n/=2;}while n%p==0{n/=p;}n==1
    }
    fn transform(t:&[[i64;4];4],v:[i64;4])->[i64;4]{
        std::array::from_fn(|i|(0..4).map(|j|t[i][j]*v[j]).sum())
    }
    fn verify_similarity(t:&[[i64;4];4],m:i64){
        for i in 0..4{for j in 0..4{
            assert_eq!((0..4).map(|k|t[k][i]*t[k][j]).sum::<i64>(),if i==j{m}else{0});
        }}
    }
    fn eligible(w:[i64;4])->bool{
        (0..4).any(|i|smooth(w[i],3)&&(0..4).any(|j|i!=j&&smooth(w[j],5)))
    }
    #[test]
    fn special_subclass_rotations(){
        let t5=[[2,0,1,0],[0,2,0,1],[1,0,-2,0],[0,1,0,-2]];
        let t2=[[1,0,1,0],[0,1,0,1],[1,0,-1,0],[0,1,0,-1]];
        verify_similarity(&t5,5);verify_similarity(&t2,2);
        for u in [1,2,3,6,9,12]{for v in [1,2,5,10,25,50]{
            assert!(eligible(transform(&t5,[u,v,u,v])));
            assert!(eligible(transform(&t2,[u,v,0,0])));
            assert!(eligible(transform(&t2,[u,v,u,v])));
        }}
    }
    #[test]
    fn finite_adaptive_menu_failure(){
        let t3=[[1,1,1,0],[-1,1,0,1],[-1,0,1,-1],[0,-1,1,1]];
        let t5=[[2,1,0,0],[-1,2,0,0],[0,0,2,1],[0,0,-1,2]];
        let t2=[[1,0,1,0],[0,1,0,1],[1,0,-1,0],[0,1,0,-1]];
        verify_similarity(&t3,3);verify_similarity(&t5,5);verify_similarity(&t2,2);
        let menu=[t3,t5,t2];
        let found=(1..=12).any(|k|(0..=40).any(|x|(0..=40).any(|y|
            menu.iter().all(|t|!eligible(transform(t,[1<<k,1,x,y])))
        )));
        assert!(found);
    }
}

#[cfg(test)]
mod primitive_ratio_tests {
    use std::collections::BTreeSet;
    #[test]
    fn primitive_ratio_uniqueness(){
        let mut ratios=BTreeSet::new();let mut norms=BTreeSet::new();
        for (a,c) in [(0u32,0u32),(1,0),(0,1)]{
            for b in 0..=8u32{for d in 0..=8u32{
                let u=2u64.pow(a)*3u64.pow(b);let v=2u64.pow(c)*5u64.pow(d);
                let g=if a==1&&c==1{2}else{1};
                assert!(ratios.insert((u/g,v/g)));
                norms.insert(u*u+v*v);
            }}
        }
        assert_eq!(ratios.len(),243);
        assert!(norms.len()<=243);
    }
}

#[cfg(test)]
mod sparse_shift_tests {
    use std::collections::BTreeSet;
    #[test]
    fn separated_shift_box(){
        let shifts:Vec<u64>=(5..=8).flat_map(|b|(0..=2).map(move|d|9u64.pow(b)+25u64.pow(d))).collect();
        assert_eq!(shifts.len(),12);
        assert_eq!(shifts.iter().copied().collect::<BTreeSet<_>>().len(),shifts.len());
        assert!(shifts.iter().all(|s|s%8==2));
        for &p in &[7u64,11,13,17,19,23,31]{
            let mut z=9%p;let mut h=1;
            while z!=1{z=z*9%p;h+=1;}
            for &s in &shifts{
                let count=shifts.iter().filter(|&&t|t%p==s%p).count();
                assert!(count<=3*((4+h-1)/h));
            }
        }
    }
    #[test]
    fn primitive_five_residual_injection(){
        fn prime(mut n:u64)->bool{
            if n==0{return false;}
            let mut p=2;while p<=n/p{
                if n%p==0{if p%4!=1{return false;}while n%p==0{n/=p;}}p+=1;
            }n==1||n%4==1
        }
        let a:Vec<u64>=(1..=1000).filter(|&n|prime(n)).collect();
        let a5:BTreeSet<u64>=(1..=5000).filter(|&n|n%8==5&&prime(n)).collect();
        let one:Vec<_>=a.iter().filter(|&&n|n%8==1).map(|&n|5*n).collect();
        let five:Vec<_>=a.iter().filter(|&&n|n%8==5).copied().collect();
        assert!(one.iter().chain(&five).all(|n|a5.contains(n)));
        assert!(2*a5.len()>=a.len());
    }
}

#[cfg(test)]
mod weighted_local_tests {
    #[test]
    fn residue_density_product(){
        fn rho(q:usize)->Vec<usize>{
            let mut out=vec![0;q];for x in 0..q{for y in 0..q{out[(x*x+y*y)%q]+=1;}}out
        }
        let r3=rho(3);let r8=rho(8);let r24=rho(24);
        assert_eq!(r3,vec![1,4,4]);assert_eq!(r8[5],16);
        for t in 0..24{assert_eq!(r24[t],r3[t%3]*r8[t%8]);}
        for n in [7usize,15,23]{assert_eq!(r24[(n+24-10)%24],16*r3[(n+2)%3]);}
    }
}

#[cfg(test)]
mod periodic_kernel_tests {
    fn gcd(mut a:u64,mut b:u64)->u64{while b!=0{let r=a%b;a=b;b=r;}a}
    fn mobius(mut n:u64)->i64{
        let mut mu=1;let mut p=2;while p<=n/p{
            if n%p==0{n/=p;mu=-mu;if n%p==0{return 0;}}p+=1;
        }if n>1{-mu}else{mu}
    }
    fn ramanujan(q:u64,h:u64)->i64{
        (1..=gcd(q,h)).filter(|&d|q%d==0&&h%d==0)
            .map(|d|d as i64*mobius(q/d)).sum()
    }
    #[test]
    fn local_kernel_matches_residue_autocorrelation(){
        for q in 1..=100u64{
            let mut rho=vec![0u64;q as usize];
            for x in 0..q{for y in 0..q{rho[((x*x+y*y)%q) as usize]+=1;}}
            for h in 0..q{
                let lhs:u64=(0..q).map(|t|rho[t as usize]*rho[((t+h)%q) as usize]).sum();
                let rhs:i64=(1..=q).filter(|&d|q%d==0).map(|d|{
                    let w=if d%2==1{1}else if d%4==0{4}else{0};
                    w*ramanujan(d,h)*(q/d).pow(2) as i64
                }).sum();
                assert_eq!(lhs as i64,q as i64*rhs,"q={q},h={h}");
            }
        }
    }
    #[test]
    fn odd_kernel_divisor_expansion(){
        for r in (1..=151u64).step_by(2){for h in 1..=100u64{
            let lhs:i64=(1..=r).filter(|&q|r%q==0)
                .map(|q|ramanujan(q,h)*(r/q).pow(2) as i64).sum();
            let rhs:i64=(1..=r).filter(|&d|r%d==0&&h%d==0).map(|d|{
                (1..=r/d).filter(|&k|(r/d)%k==0)
                    .map(|k|d as i64*mobius(k)*(r/(d*k)).pow(2) as i64).sum::<i64>()
            }).sum();
            assert_eq!(lhs,rhs);
        }}
    }
}

#[cfg(test)]
mod periodic_tail_tests {
    fn gcd(mut a:usize,mut b:usize)->usize{while b!=0{let r=a%b;a=b;b=r;}a}
    fn orbit(base:usize,q:usize)->Vec<usize>{
        let mut seen=vec![None;q];let mut seq=Vec::new();let mut x=1%q;
        while seen[x].is_none(){seen[x]=Some(seq.len());seq.push(x);x=x*base%q;}
        seq[seen[x].unwrap()..].to_vec()
    }
    #[test]
    fn eventual_orbit_and_collision_bound(){
        for q in 1..=300usize{
            let u=orbit(9,q);let v=orbit(25,q);let mut qp=q;
            while qp%3==0{qp/=3;}
            assert_eq!(u.len(),orbit(9,qp).len());
            assert!(u.iter().all(|&s|gcd(s,qp)==1));
            let mut hist=vec![0usize;q];
            for &s in &u{for &t in &v{hist[(s+t)%q]+=1;}}
            assert!(hist.iter().all(|&count|count<=v.len()));
            assert!(hist.iter().map(|&z|z*z).sum::<usize>()<=u.len()*v.len()*v.len());
        }
    }
    #[test]
    fn selected_cylinders_have_eventual_orbit_witness(){
        for q in [8usize,24,72,200,392,504,968,1800,3528]{
            let u=orbit(9,q);let v=orbit(25,q);
            let mut sq=vec![false;q];for x in 0..q{sq[x*x%q]=true;}
            let a:Vec<_>=(0..q).filter(|&x|sq[x]).collect();
            let mut two=vec![false;q];
            for &x in &a{for &y in &a{two[(x+y)%q]=true;}}
            for n in (7..q).step_by(8){
                assert!(u.iter().any(|&s|v.iter().any(|&t|two[(n+2*q-s-t)%q])),"q={q} n={n}");
            }
        }
    }
}

#[cfg(test)]
mod relative_martingale_tests {
    #[test]
    fn prime_local_update_exact(){
        for p in [3usize,5,7,11,13,19]{
            let q=p*p;
            let mut rho=vec![0usize;q];
            for x in 0..q{for y in 0..q{rho[(x*x+y*y)%q]+=1;}}
            let chi=if p%4==1{1i64}else{-1};
            for n in 0..p {
                for s in 0..p{
                    let count:usize=(0..p).map(|j|rho[(n+q-s-j*p)%q]).sum();
                    // Each pair modulo p has p^2 lifts modulo p^2.
                    let expected=(p as i64).pow(2)*(p as i64-chi+if n==s{chi*p as i64}else{0});
                    assert_eq!(count as i64,expected,"p={p},n={n},s={s}");
                }
            }
        }
    }
    #[test]
    fn posterior_collision_variance_identity(){
        for p in [3i64,5,7,11,13]{
            let chi=if p%4==1{1}else{-1};
            for counts in [vec![1;p as usize],(1..=p).collect::<Vec<_>>(),{
                let mut v=vec![0;p as usize];v[0]=1;v
            }]{
                let total:i64=counts.iter().sum();
                // (p*total)*(R-1) = chi*(p*count-total)
                let diffs:Vec<_>=counts.iter().map(|&c|chi*(p*c-total)).collect();
                assert_eq!(diffs.iter().sum::<i64>(),0);
                assert_eq!(diffs.iter().map(|d|d*d).sum::<i64>(),
                    p*p*counts.iter().map(|c|c*c).sum::<i64>()-p*total*total);
                assert!(diffs.iter().all(|&d|p*total+d>0));
            }
        }
    }
}

#[cfg(test)]
mod all_prime_collision_tests {
    #[test]
    fn local_second_likelihood_and_general_collision_formula(){
        // Exact finite analogue at p^2: arbitrary posterior weights on shift residues.
        for p in [3usize,5,7,11] {
            let q=p*p;
            let mut rho=vec![0i128;q];
            for x in 0..q{for y in 0..q{rho[(x*x+y*y)%q]+=1;}}
            let p=p as i128;let q=q as i128;
            assert_eq!(rho.iter().map(|&x|x*x).sum::<i128>(),q.pow(3)*(1)+q.pow(3)/p-q.pow(3)/p.pow(3));
            for weights in [vec![(0usize,1i128)],vec![(0,1),(1,2),(p as usize,3)],vec![(0,1),(p as usize,1)]]{
                let total:i128=weights.iter().map(|&(_,w)|w).sum();
                let mut coarse=vec![0i128;p as usize];let mut fine=vec![0i128;q as usize];
                for &(s,w) in &weights{coarse[s%(p as usize)]+=w;fine[s]+=w;}
                let c1=coarse.iter().map(|&w|w*w).sum::<i128>();
                let c2=fine.iter().map(|&w|w*w).sum::<i128>();
                let lhs:i128=(0..q as usize).map(|n|{
                    let a=weights.iter().map(|&(s,w)|w*rho[(n+q as usize-s)%q as usize]).sum::<i128>();
                    (a-q*total).pow(2)
                }).sum();
                // Multiply the primitive-character-block variance by q^3 total^2.
                let rhs=p.pow(4)*(p*c1-total*total)+p.pow(2)*(p.pow(2)*c2-p*c1);
                assert_eq!(lhs,rhs);
            }
        }
    }
    #[test]
    fn posterior_collision_cauchy_control(){
        let likelihood=[1i64,0,3,4,1,2];
        let atoms=[0usize,0,1,1,1,2];
        let mut sums=[0i64;3];let mut counts=[0i64;3];
        for (&l,&t) in likelihood.iter().zip(&atoms){sums[t]+=l;counts[t]+=1;}
        let max_atom=*counts.iter().max().unwrap();
        assert!(sums.iter().map(|s|s*s).sum::<i64>()<=max_atom*likelihood.iter().map(|l|l*l).sum::<i64>());
    }
}

#[cfg(test)]
mod three_exponent_tests {
    #[test]
    fn separated_three_exponent_box_and_parity(){
        use std::collections::BTreeSet;
        for r in [1u64,2,3,5,6]{
            let c=if r%4==1{4}else{1};
            let mut s=BTreeSet::new();
            for a in 5..=8 {for b in 0..=2 {for d in 0..=1{
                let v=4u64.pow(a)*9u64.pow(b)+c*25u64.pow(d);
                assert!(s.insert(v));assert_eq!(v%8,c);
                assert!(matches!((r+8-v%8)%8,1|2|5));
            }}}
            assert_eq!(s.len(),24);
        }
        for h in 3..=8{
            let q=1usize<<h;let mut rho=vec![0usize;q];
            for x in 0..q{for y in 0..q{rho[(x*x+y*y)%q]+=1;}}
            for t in 0..q{if matches!(t%8,1|2|5){assert_eq!(rho[t],2*q);}}
        }
    }
}

#[cfg(test)]
mod isolated_factor_tests {
    fn pow(mut x:usize,mut e:usize,p:usize)->usize{
        let mut z=1;
        while e!=0{if e%2==1{z=z*x%p;}x=x*x%p;e/=2;}
        z
    }
    #[test]
    fn exponential_line_fibers(){
        for (p,r) in [(7usize,3usize),(11,5),(23,11),(47,23)]{
            assert_eq!(pow(9%p,r,p),1);
            assert_eq!(pow(25%p,r,p),1);
            assert_ne!(9%p,1);assert_ne!(25%p,1);
            for a in [1usize,4%p,9%p]{for b in [1usize,4%p,9%p]{
                if a==0||b==0{continue;}
                for e in 0..r{for f in 0..r{
                    if e==0&&f==0{continue;}
                    let mut hist=vec![0usize;p];
                    for j in 0..r{
                        let t=(a*pow(9%p,e*j%r,p)+b*pow(25%p,f*j%r,p))%p;
                        hist[t]+=1;
                    }
                    assert!(hist.iter().all(|&m|m*m<=m+r-1),"p={p} e={e} f={f}");
                }}
            }}
        }
    }
}

#[cfg(test)]
mod nonisolated_factor_tests {
    fn order(a:usize,p:usize)->usize {
        if a%p==0{return 1;}
        let mut x=a%p;let mut o=1;
        while x!=1{x=x*a%p;o+=1;}o
    }
    fn prime(n:usize)->bool{n>=2&&(2..n).all(|d|n%d!=0)}
    #[test]
    fn nonisolated_examples(){
        for (p,r,expected_i,expected_j) in [
            (67usize,11usize,vec![23usize],vec![]),
            (139,23,vec![47],vec![]),
            (43,7,vec![],vec![29]),
        ]{
            for a in [9,25]{let o=order(a,p);assert_eq!(o%r,0);assert_ne!(o%(r*r),0);}
            let mut i=Vec::new();let mut j=Vec::new();
            for q in (3..p).filter(|&q|q!=r&&prime(q)){
                let a=order(9,q);let b=order(25,q);
                if a%r==0||b%r==0{
                    assert_ne!(a%(r*r),0);assert_ne!(b%(r*r),0);
                    if q%4==3{i.push(q);}else{assert!(2*q>p);j.push(q);}
                }
            }
            assert_eq!(i,expected_i);assert_eq!(j,expected_j);
            let m=(1..=r).filter(|&m|m*(m-1)<=r-1).max().unwrap();
            // For the sole split example, B<20 follows from depth <=18.
            let b=if j.is_empty(){1}else{20};
            assert!((p+1)*(r-(i.len()+1)*m)>=r*b);
        }
    }
}

#[cfg(test)]
mod common_cutoff_tests {
    fn chi(d:u64)->i64{match d%4{1=>1,3=>-1,_=>0}}
    fn isqrt(n:u64)->u64{
        let mut x=0;while (x+1)*(x+1)<=n{x+=1;}x
    }
    fn r2(m:u64)->i64{4*(1..=m).filter(|&d|m%d==0).map(chi).sum::<i64>()}
    #[test]
    fn common_cutoff_bounded_error(){
        for n in (1007u64..=10007).step_by(80){
            let x=isqrt(n);
            let mut shifts=std::collections::BTreeSet::new();
            for b in 0..=4{for d in 0..=3{
                let s=9u64.pow(b)+25u64.pow(d);
                if s<=3*x{shifts.insert(s);}
            }}
            let lhs=shifts.iter().map(|&s|r2(n-s)).sum::<i64>();
            let rhs=8*(1..=x).map(|d|chi(d)*shifts.iter().filter(|&&s|(n-s)%d==0).count() as i64).sum::<i64>();
            // C<=3: each extra divisor and complementary divisor is in [sqrt(n)-3,sqrt(n)].
            assert!((lhs-rhs).abs()<=8*16+4*4);
        }
    }
}

#[cfg(test)]
mod greedy_crt_tests {
    #[test]
    fn greedy_cover_and_individual_completion(){
        use std::collections::BTreeSet;
        let mut shifts=BTreeSet::new();
        for (a,c) in [(0u32,0u32),(1,0),(0,1)]{
            for b in 0..=3{for d in 0..=3{
                shifts.insert(4u64.pow(a)*9u64.pow(b)+4u64.pow(c)*25u64.pow(d));
            }}
        }
        let mut remaining=shifts.iter().copied().collect::<Vec<_>>();
        let mut constraints=Vec::new();
        for p in [3u64,7,11,19,23]{
            let q=p*p;
            let covers=|r:u64,s:u64|{let diff=(r+q-s%q)%q;diff!=0&&diff%p==0};
            let (r,count)=(0..q).map(|r|(r,remaining.iter().filter(|&&s|covers(r,s)).count()))
                .max_by_key(|x|x.1).unwrap();
            assert!(count as u64*q>=remaining.len() as u64*(p-1));
            remaining.retain(|&s|!covers(r,s));constraints.push((p,r));
        }
        fn prime(p:u64)->bool{p>=2&&(2..).take_while(|d|d*d<=p).all(|d|p%d!=0)}
        let mut next=31;
        for s in remaining{
            while next%4!=3||!prime(next){next+=1;}
            constraints.push((next,(s+next)%(next*next)));next+=1;
        }
        assert!(constraints.iter().all(|&(p,_)|p%4==3&&prime(p)));
        assert_eq!(constraints.iter().map(|&(p,_)|p).collect::<BTreeSet<_>>().len(),constraints.len());
        for s in shifts{assert!(constraints.iter().any(|&(p,r)|{
            let q=p*p;let diff=(r+q-s%q)%q;diff!=0&&diff%p==0
        }));}
    }
}

#[cfg(test)]
mod pointwise_parity_sieve_tests {
    fn pow(mut a:u64,mut e:u64,m:u64)->u64{
        let mut v=1;
        while e>0{if e%2==1{v=v*a%m;}a=a*a%m;e/=2;}v
    }
    #[test]
    fn principal_unit_parity_choices(){
        for (p,b) in [(3u64,25u64),(7,9),(11,25),(19,9)]{
            let q=p*p*p;
            assert_ne!(pow(b,p-1,p*p),1);
            for residue in 0..p{
                let fixed=pow(b,residue,q);
                let target=fixed;
                let mut count=0;
                for k in 0..p*p{
                    let shift=pow(b,residue+(p-1)*k,q);
                    let diff=(target+q-shift)%q;
                    if diff!=0&&diff%(p*p)==0{count+=1;}
                }
                assert_eq!(count,p-1);
            }
        }
    }
    #[test]
    fn complete_period_two_prime_parity_sieve(){
        // 3^3 and 7^3: common exponent period lcm(18,294)=882.
        let q=882u64;
        let m=27*343;
        let u=(0..q).map(|b|{
            // canonical representative >=2, to stabilize the nonunit 3-part.
            pow(9,b+q,m)
        }).collect::<Vec<_>>();
        let v=(0..q).map(|d|pow(25,d,m)).collect::<Vec<_>>();
        for n in [0u64,1,2,7,31,77]{
            let mut count=0u64;
            for &a in &u{for &b in &v{
                let diff=(n+2*m-a-b)%m;
                if [3u64,7].iter().all(|&p|
                    diff%p!=0||(diff%(p*p)==0&&diff%(p*p*p)!=0)
                ){count+=1;}
            }}
            assert!(count*9*49>=q*q*2*6);
        }
    }
}

#[cfg(test)]
mod private_prime_barrier_tests {
    #[test]
    fn private_large_prime_obstructions_in_actual_shift_row() {
        use std::collections::BTreeSet;
        let n=10_086_935u64;
        assert_eq!(n%8,7);
        let factors=[(1487u64,6779u64),(1667,6047),(1091,9239)];
        let mut seen=BTreeSet::new();
        for (d,(p,q)) in factors.into_iter().enumerate(){
            let s=9u64.pow(4)+25u64.pow(d as u32);
            assert_eq!(n-s,p*q);
            for a in [p,q]{
                assert!(a>625&&a%4==3);
                assert!((2..).take_while(|v|v*v<=a).all(|v|a%v!=0));
                assert!(seen.insert(a));
            }
            let mut budget=100_000;
            assert_eq!(super::two_square(n-s,&mut budget),Ok(false));
        }
        assert_eq!(seen.len(),6);
    }
}

#[cfg(test)]
mod greedy_near_square_tests {
    #[test]
    fn all_greedy_shifts_fail_at_607_despite_representation(){
        let n=607u64;
        assert_eq!(81+4+81+441,n);
        let mut count=0;
        for (a,c) in [(0u32,0u32),(1,0),(0,1)]{
            for b in 0..{
                let u=4u64.pow(a)*9u64.pow(b);
                if u>=n{break;}
                for d in 0..{
                    let s=u+4u64.pow(c)*25u64.pow(d);
                    if s>n{break;}
                    count+=1;
                    let m=n-s;
                    let x=super::isqrt(m);
                    let y=super::isqrt(m-x*x);
                    assert_ne!(x*x+y*y,m,"{a},{b},{c},{d}");
                }
            }
        }
        assert_eq!(count,18);
    }
}
