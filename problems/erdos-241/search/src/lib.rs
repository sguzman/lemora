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
