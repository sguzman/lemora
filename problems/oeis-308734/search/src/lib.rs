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
