//! Exact finite B3 diagnostics; repetitions allowed.
use std::collections::{BTreeMap,BTreeSet};
#[derive(Debug,Clone,PartialEq,Eq)]
pub enum Error{InvalidInput,Overflow,Budget}
pub fn is_b3(a:&[i64],budget:usize)->Result<bool,Error>{
    let mut seen=BTreeSet::new();let mut work=budget;
    if a.iter().any(|&x|x<1)||a.windows(2).any(|w|w[0]>=w[1]){
        return Err(Error::InvalidInput);
    }
    for (i,&x) in a.iter().enumerate(){for (j,&y) in a.iter().enumerate().skip(i){
        for &z in &a[j..]{
            work=work.checked_sub(1).ok_or(Error::Budget)?;
            let sum=x as i128+y as i128+z as i128;
            if !seen.insert(sum){return Ok(false);}
        }
    }}
    Ok(true)
}
pub fn signed_counts(a:&[i64],mut budget:usize)->Result<(BTreeMap<i128,u128>,BTreeMap<i128,u128>),Error>{
    if a.iter().any(|&x|x<1)||a.windows(2).any(|w|w[0]>=w[1]){
        return Err(Error::InvalidInput);
    }
    let mut good=BTreeMap::new();let mut bad=BTreeMap::new();
    for &x in a{for &y in a{for &z in a{
        budget=budget.checked_sub(1).ok_or(Error::Budget)?;
        let target=if z==x||z==y{&mut bad}else{&mut good};
        *target.entry(x as i128+y as i128-z as i128).or_insert(0)+=1;
    }}}
    Ok((good,bad))
}
#[cfg(test)]
mod tests{
    use super::*;
    fn oracle(a:&[i64])->bool{
        let mut sums=BTreeMap::new();
        for &x in a{for &y in a{for &z in a{
            let mut t=[x,y,z];t.sort_unstable();
            if let Some(old)=sums.insert(x as i128+y as i128+z as i128,t){if old!=t{return false;}}
        }}}
        true
    }
    fn convolution(a:&[u128],b:&[u128])->Vec<u128>{
        let mut c=vec![0;a.len()+b.len()-1];
        for (i,&x) in a.iter().enumerate(){for (j,&y) in b.iter().enumerate(){c[i+j]+=x*y;}}
        c
    }
    #[test]
    fn exhaustive_b3_signed_packing(){
        let mut valid=0;
        for mask in 0..1usize<<12{
            let a:Vec<_>=(1..=12i64).filter(|&i|mask>>(i-1)&1!=0).collect();
            let b=is_b3(&a,10000).unwrap();assert_eq!(b,oracle(&a));
            if !b||a.is_empty(){continue;}valid+=1;
            let (g,e)=signed_counts(&a,10000).unwrap();let k=a.len() as u128;
            assert!(g.values().all(|&x|x<=2));
            assert!(g.keys().all(|x|!e.contains_key(x)));
            assert_eq!(e.len(),a.len());
            for &x in &a{assert_eq!(e[&(x as i128)],2*k-1);}
            assert_eq!(g.values().sum::<u128>(),k*(k-1)*(k-1));
            for h in 1..=5usize{
                let mut f=vec![0;12+h];
                for &x in &a{for j in 0..h{f[x as usize+j]+=1;}}
                let pair=convolution(&f,&f);let mut rev=f.clone();rev.reverse();
                let triple=convolution(&pair,&rev);let h=h as u128;
                let bound=2*h*h*h+k*(2*k-1)*h*h;
                assert!(triple.iter().all(|&x|x<=bound));
                assert!(pair.iter().map(|&x|x*x).sum::<u128>()<=k*h*bound);
            }
        }
        assert!(valid>0&&valid<4096);
    }
    #[test]
    fn repetitions_and_budget(){
        assert_eq!(is_b3(&[1,2,4],100),Ok(false)); // 1+1+4=2+2+2
        assert_eq!(is_b3(&[1,4,10],100),Ok(false)); // 1+1+10=4+4+4
        assert_eq!(is_b3(&[1,4,16],100),Ok(true));
        assert_eq!(is_b3(&[1,1],100),Err(Error::InvalidInput));
        assert_eq!(is_b3(&[1,4,16],0),Err(Error::Budget));
        assert_eq!(signed_counts(&[1,4,16],0),Err(Error::Budget));
    }
}

#[cfg(test)]
mod residue_tests {
    use super::*;
    fn conv(a:&[i128],b:&[i128])->Vec<i128>{
        let mut c=vec![0;a.len()+b.len()-1];
        for (i,&x) in a.iter().enumerate(){for (j,&y) in b.iter().enumerate(){c[i+j]+=x*y;}}
        c
    }
    fn energy(a:&[i128])->i128{a.iter().map(|&x|x*x).sum()}
    fn smooth(a:&[i64],r:usize,h:usize)->Vec<Vec<i128>>{
        let mut f=vec![vec![0;12+h];r];
        for &a in a{for j in 0..h{f[a as usize%r][a as usize+j]+=1;}}
        f
    }
    #[test]
    fn residue_conditioned_energy(){
        for mask in 1..1usize<<12{
            let a:Vec<_>=(1..=12i64).filter(|&i|mask>>(i-1)&1!=0).collect();
            if !is_b3(&a,10000).unwrap(){continue;}
            let k=a.len() as i128;
            for r in 2..=4usize{
                let h=2*r;
                let f=smooth(&a,r,h);
                let len=f[0].len();
                let mut p=vec![vec![0;2*len-1];r];
                for i in 0..r{for j in 0..r{
                    let c=conv(&f[i],&f[j]);
                    for (z,&v) in p[(i+j)%r].iter_mut().zip(&c){*z+=v;}
                }}
                let mut max=0;
                for residue in 0..r{
                    let mut t=vec![0;3*len-2];
                    for j in 0..r{
                        let mut rev=f[j].clone();rev.reverse();
                        let c=conv(&p[(residue+j)%r],&rev);
                        for (z,&v) in t.iter_mut().zip(&c){*z+=v;}
                    }
                    max=max.max(*t.iter().max().unwrap());
                }
                let h=h as i128;let r_i=r as i128;
                let bound=2*h*h*h/r_i+k*(2*k-1)*h*h;
                assert!(max<=bound);
                let e=p.iter().map(|z|energy(z)).sum::<i128>();
                assert!(e<=k*h*bound);
                let total:Vec<_>=(0..len).map(|i|f.iter().map(|z|z[i]).sum()).collect();
                let ordinary=energy(&conv(&total,&total));
                assert!(ordinary<=r_i*e);
                if r==2{
                    let sign:Vec<_>=f[0].iter().zip(&f[1]).map(|(x,y)|x-y).collect();
                    let signed=energy(&conv(&sign,&sign));
                    assert_eq!(2*e,ordinary+signed);
                    let mass=sign.iter().sum::<i128>();
                    assert!(signed*(2*len-1) as i128>=mass.pow(4));
                }
            }
        }
    }
}

/// Fixed rational density with signed-triple L-infinity < 581/1000.
/// Exact certificate: all quadratic endpoints and interior maxima,
/// no sampling or floating point required.
pub const PEAK_WEIGHTS: [i128;64] = [800,335,318,231,203,210,181,171,164,155,150,146,141,138,119,132,130,128,126,124,125,121,104,119,118,102,101,132,102,100,102,101,101,102,100,102,132,101,102,118,119,104,121,125,124,126,128,130,132,119,138,141,146,150,155,164,171,181,210,203,231,318,335,800];
#[cfg(test)]
mod peak_tests{
    use super::*;
    fn conv(a:&[i128],b:&[i128])->Vec<i128>{
        let mut c=vec![0;a.len()+b.len()-1];
        for (i,&x) in a.iter().enumerate(){for (j,&y) in b.iter().enumerate(){c[i+j]+=x*y;}}
        c
    }
    #[test]
    fn exact_rational_peak_certificate(){
        let w=PEAK_WEIGHTS;let n=w.len() as i128;
        let total=w.iter().sum::<i128>();
        assert_eq!(total,10858);
        assert!(w.iter().all(|&x|x>0));
        assert!(w.iter().eq(w.iter().rev()));
        let mut rev=w;rev.reverse();
        let c=conv(&conv(&w,&w),&rev);
        let at=|j:isize| if j<0{0}else{c.get(j as usize).copied().unwrap_or(0)};
        let mut checks=0;
        let check=|num:i128,den:i128|{
            assert!(den>0);
            assert!(1000*n*num<581*2*total.pow(3)*den);
        };
        for j in 0..=c.len() as isize+1{
            let x=at(j);let y=at(j-1);let z=at(j-2);
            let a=x-2*y+z;let b=2*(y-z);let d=y+z;
            check(d,1);check(a+b+d,1);checks+=2;
            if a<0&&b>0&&b< -2*a{
                check(d*(-4*a)+b*b,-4*a);checks+=1;
            }
        }
        assert_eq!(checks,400);
    }
}

/// Necessary signed packing condition for equal-width blocks in a B3 set.
/// The input contains the nonzero cardinalities of occupied blocks.
/// This is only a necessary filter; true is not an existence certificate.
pub fn block_packing_feasible(sizes:&[usize],width:usize)->Result<bool,Error>{
    if width==0||sizes.iter().any(|&k|k==0||k>width){return Err(Error::InvalidInput);}
    let capacity=(width as u128).checked_mul(3).and_then(|x|x.checked_sub(2)).ok_or(Error::Overflow)?;
    let mut total=0u128;
    for &k in sizes{
        let k=k as u128;
        total=total.checked_add(k.checked_mul(k-1).ok_or(Error::Overflow)?).ok_or(Error::Overflow)?;
    }
    for &k in sizes{
        let k=k as u128;
        let own=k.checked_mul(k-1).ok_or(Error::Overflow)?;
        let others=k.checked_mul(total-own).ok_or(Error::Overflow)?;
        // k²(k-1)/2 = k * binom(k,2); divide an even factor first.
        let pairs=own/2;
        let local=k.checked_mul(pairs).ok_or(Error::Overflow)?;
        let count=others.checked_add(local).and_then(|x|x.checked_add(k)).ok_or(Error::Overflow)?;
        if count>capacity{return Ok(false);}
    }
    Ok(true)
}
#[cfg(test)]
mod block_tests{
    use super::*;
    #[test]
    fn exhaustive_local_signed_packing(){
        let mut cases=0;
        for mask in 1..1usize<<12{
            let a:Vec<_>=(1..=12i64).filter(|&x|mask>>(x-1)&1!=0).collect();
            if !is_b3(&a,10000).unwrap(){continue;}
            for w in 1..=12usize{
                let mut groups=BTreeMap::<usize,Vec<i64>>::new();
                for &x in &a{groups.entry((x as usize-1)/w).or_default().push(x);}
                let sizes:Vec<_>=groups.values().map(Vec::len).collect();
                assert_eq!(block_packing_feasible(&sizes,w),Ok(true));
                let total:usize=sizes.iter().map(|&k|k*(k-1)).sum();
                for (&i,xs) in &groups{
                    let k=xs.len();let mut used=BTreeSet::new();
                    for &x in xs{assert!(used.insert(x as i128));}
                    for (&j,ys) in &groups{
                        for &x in xs{for &y in ys{for &z in ys{
                            if y==z||x==z||(i==j&&x>y){continue;}
                            let v=x as i128+y as i128-z as i128;
                            assert!(used.insert(v));
                        }}}
                    }
                    assert_eq!(used.len(),k+k*(total-k*(k-1))+k*k*(k-1)/2);
                    let origin=(i*w) as i128;let w=w as i128;
                    assert!(used.iter().all(|&x|x>=origin+2-w&&x<=origin+2*w-1));
                    assert!(used.len()<= (3*w-2) as usize);
                }
                cases+=1;
            }
        }
        assert!(cases>0);
    }
    #[test]
    fn uniform_fiber_obstruction(){
        assert_eq!(block_packing_feasible(&[2,2],3),Ok(false));
        assert_eq!(block_packing_feasible(&[2,2],4),Ok(true));
        assert_eq!(block_packing_feasible(&[3,3,3,3],12),Ok(false));
        assert_eq!(block_packing_feasible(&[1;100],1),Ok(true));
        assert_eq!(block_packing_feasible(&[0],1),Err(Error::InvalidInput));
        assert_eq!(block_packing_feasible(&[2],1),Err(Error::InvalidInput));
    }
}

#[cfg(test)]
mod translated_lift_tests{
    use super::*;
    fn b2(a:&[i64])->bool{
        let mut seen=BTreeSet::new();
        for (i,&x) in a.iter().enumerate(){for &y in &a[i..]{
            if !seen.insert(x+y){return false;}
        }}
        true
    }
    #[test]
    fn all_small_translated_fiber_pairs(){
        let mut checked=0;
        for h in 2..=5usize{
            for a in 0..h{for b in 0..h{
                for x in 0..1usize<<h{for y in 0..1usize<<h{
                    let mut set:Vec<_>=(0..h).filter(|&i|x>>i&1!=0)
                        .map(|i|(1+(i+a)%h) as i64).collect();
                    set.extend((0..h).filter(|&i|y>>i&1!=0)
                        .map(|i|(1+h+(i+b)%h) as i64));
                    set.sort_unstable();
                    if b2(&set){
                        assert!((x&y).count_ones()<=2);
                        assert!(set.len()<=h+2);
                        let k=set.len();
                        assert!(k*k<=h*(k+4));
                    }
                    checked+=1;
                }}
            }}
        }
        assert_eq!(checked,30336);
    }
    #[test]
    fn translated_modular_b3_full_copies_fail(){
        // {0,1,4} is B3 mod 26: its ten multiset triple sums are distinct.
        let s=[0usize,1,4];let h=26usize;
        let mut sums=BTreeSet::new();
        for i in 0..3{for j in i..3{for k in j..3{
            assert!(sums.insert((s[i]+s[j]+s[k])%h));
        }}}
        for a in 0..h{for b in 0..h{
            let mut set:Vec<_>=s.iter().map(|&i|(1+(i+a)%h) as i64).collect();
            set.extend(s.iter().map(|&i|(1+h+(i+b)%h) as i64));
            set.sort_unstable();
            assert!(!b2(&set));
            assert_eq!(is_b3(&set,1000),Ok(false));
        }}
    }
}

#[cfg(test)]
mod affine_line_tests {
    use super::*;
    fn mul(x:usize,y:usize,p:usize,f:[usize;3])->usize{
        let mut a=x;let mut b=y;let mut aa=[0;3];let mut bb=[0;3];
        for i in 0..3{aa[i]=a%p;a/=p;bb[i]=b%p;b/=p;}
        let mut c=[0usize;5];
        for i in 0..3{for j in 0..3{c[i+j]=(c[i+j]+aa[i]*bb[j])%p;}}
        for i in (3..=4).rev(){
            let x=c[i];
            for j in 0..3{c[i-3+j]=(c[i-3+j]+p-(x*f[j])%p)%p;}
        }
        c[0]+p*c[1]+p*p*c[2]
    }
    fn logs(p:usize)->Vec<usize>{
        let v=p*p*p;
        let f=(0..v).map(|x|[x%p,x/p%p,x/p/p])
            .find(|f|(0..p).all(|x|(x*x*x+f[2]*x*x+f[1]*x+f[0])%p!=0)).unwrap();
        for g in 2..v{
            let mut log=vec![usize::MAX;v];let mut x=1;
            for j in 0..v-1{
                if log[x]!=usize::MAX{break;}
                log[x]=j;x=mul(x,g,p,f);
            }
            if log[1..].iter().all(|&j|j!=usize::MAX){assert_eq!(x,1);return log;}
        }
        panic!("primitive element not found");
    }
    fn tagged_unique(a:&[(usize,usize)],h:usize,order:usize)->bool{
        let mut seen=BTreeSet::new();
        for (i,&x) in a.iter().enumerate(){for (j,&y) in a.iter().enumerate().skip(i){
            if order==2{
                if !seen.insert((x.0+y.0,(x.1+y.1)%h)){return false;}
            }else{
                for &z in &a[j..]{if !seen.insert((x.0+y.0+z.0,(x.1+y.1+z.1)%h)){return false;}}
            }
        }}
        true
    }
    #[test]
    fn independent_affine_directions_b2_not_b3(){
        let mut pairs=0;
        for p in [2usize,3,5,7]{
            let h=p*p*p-1;let log=logs(p);
            let mut lines=Vec::new();let mut differences=BTreeSet::new();
            for ell in 0..=p{
                let s:Vec<_>=(1..p*p).filter(|&x|{
                    let a=x%p;let b=x/p;
                    if ell==p{b==1}else{(a+ell*b)%p==1}
                }).map(|x|log[x]).collect();
                assert_eq!(s.len(),p);
                for &x in &s{for &y in &s{if x!=y{
                    assert!(differences.insert((x+h-y)%h));
                }}}
                lines.push(s);
            }
            assert_eq!(differences.len(),(p+1)*p*(p-1));
            for i in 0..lines.len(){for j in i+1..lines.len(){
                let a:Vec<_>=lines[i].iter().map(|&x|(0,x))
                    .chain(lines[j].iter().map(|&x|(1,x))).collect();
                assert!(tagged_unique(&a,h,2));
                assert!(!tagged_unique(&a,h,3));
                assert!(2*p+3*p*p*(p-1)>2*h);
                pairs+=1;
            }}
        }
        assert_eq!(pairs,52);
    }
}
