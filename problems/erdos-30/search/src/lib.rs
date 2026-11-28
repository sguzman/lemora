pub fn gcd(mut a:usize,mut b:usize)->usize{while b!=0{let r=a%b;a=b;b=r;}a}
fn mul(x:usize,y:usize,p:usize,f:[usize;3])->usize{
    let(mut a,mut b)=(x,y);let(mut aa,mut bb)=([0;3],[0;3]);
    for i in 0..3{aa[i]=a%p;a/=p;bb[i]=b%p;b/=p;}
    let mut c=[0usize;5];
    for i in 0..3{for j in 0..3{c[i+j]=(c[i+j]+aa[i]*bb[j])%p;}}
    for i in (3..=4).rev(){let x=c[i];for j in 0..3{c[i-3+j]=(c[i-3+j]+p-(x*f[j])%p)%p;}}
    c[0]+p*c[1]+p*p*c[2]
}
fn add(x:usize,y:usize,p:usize)->usize{
    let(mut a,mut b,mut z,mut place)=(x,y,0,1);
    for _ in 0..3{z+=((a%p+b%p)%p)*place;a/=p;b/=p;place*=p;}z
}
fn pow(mut x:usize,mut n:usize,p:usize,f:[usize;3])->usize{
    let mut z=1;
    while n>0{if n%2==1{z=mul(z,x,p,f);}x=mul(x,x,p,f);n/=2;}z
}
/// Small-prime diagnostic; not intended for large fields.
pub fn singer(p:usize)->Option<Vec<usize>>{
    if !(2..=31).contains(&p)||(2..p).any(|d|p%d==0){return None;}
    let v=p*p*p;let m=p*p+p+1;
    let f=(0..v).map(|x|[x%p,x/p%p,x/p/p]).find(|f|(0..p).all(|x|(x*x*x+f[2]*x*x+f[1]*x+f[0])%p!=0))?;
    let g=(2..v).find(|&g|{
        let mut x=g;for _ in 1..v-1{if x==1{return false;}x=mul(x,g,p,f);}x==1
    })?;
    let mut out=Vec::new();let mut x=1;
    for i in 0..m{
        let tr=add(add(x,pow(x,p,p,f),p),pow(x,p*p,p,f),p);
        if tr==0{out.push(i);}x=mul(x,g,p,f);
    }
    Some(out)
}
pub fn arc_counts(s:&[usize],m:usize,r:usize)->Vec<usize>{
    assert!(m>0&&r<=m&&s.iter().all(|&x|x<m));
    let mut b=vec![0usize;m];for &x in s{b[x]+=1;}
    let mut n=b[..r].iter().sum::<usize>();let mut out=Vec::with_capacity(m);
    for t in 0..m{out.push(n);n+=b[(t+r)%m];n-=b[t];}out
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn field_perfect_differences(){
        for p in [2,3,5,7,11]{
            let m=p*p+p+1;let s=singer(p).unwrap();assert_eq!(s.len(),p+1);
            let mut d=vec![0;m];
            for &x in &s{for &y in &s{if x!=y{d[(x+m-y)%m]+=1;}}}
            assert_eq!(d[0],0);assert!(d[1..].iter().all(|&n|n==1));
        }
        assert!(singer(4).is_none());
    }
    #[test]
    fn all_arc_moments_and_deficit(){
        for p in [2,3,5,7]{
            let m=p*p+p+1;let k=p+1;let s=singer(p).unwrap();
            let (mi,ki)=(m as i128,k as i128);
            for a in 1..m{if gcd(a,m)!=1{continue;}
                let z:Vec<_>=s.iter().map(|&x|a*x%m).collect();
                for r in 0..=m{
                    let xs=arc_counts(&z,m,r);let ri=r as i128;
                    assert_eq!(xs.iter().sum::<usize>(),k*r);
                    let mut ss=0i128;
                    for (t,&x) in xs.iter().enumerate(){
                        assert_eq!(x,z.iter().filter(|&&y|(y+m-t)%m<r).count());
                        let delta=ki*ri-mi*x as i128;ss+=delta*delta;
                        if delta<=0{continue;}
                        assert!(4*delta.pow(3)<=27*ri*mi.pow(3));
                        let h=(delta/(3*ki)) as usize;
                        let ys=arc_counts(&z,m,r-h);
                        for j in 0..=h{assert!(ys[(t+j)%m]<=x);}
                        let ds=delta-ki*h as i128;
                        assert!(ds>=0);
                        assert!((h as i128+1)*ds*ds<=mi*(ki-1)*(r-h) as i128*(m-r+h) as i128);
                    }
                    assert_eq!(ss,mi*(ki-1)*ri*(mi-ri));
                }
            }
        }
    }
    #[test]
    fn arc_edges(){
        assert_eq!(arc_counts(&[0,2],4,0),vec![0;4]);
        assert_eq!(arc_counts(&[0,2],4,4),vec![2;4]);
        assert_eq!(arc_counts(&[0,2],4,1),vec![1,0,1,0]);
    }
}

#[cfg(test)]
mod smoothing_tests {
    use std::collections::BTreeSet;
    #[test]
    fn exact_weighted_defect(){
        let n=10usize;
        for mask in 1..(1usize<<n){
            let a:Vec<usize>=(0..n).filter(|&i|mask>>i&1!=0).collect();
            let mut diffs=BTreeSet::new();let mut good=true;
            for (i,&x) in a.iter().enumerate(){
                for &y in &a[..i]{if !diffs.insert(x-y){good=false;}}
            }
            if !good{continue;}
            for w in [&[1i128][..],&[1,1,1,1],&[3,0,2,1,4]]{
                let h=w.len();let l=(n+h-1) as i128;let k=a.len() as i128;
                let mass=w.iter().sum::<i128>();let q=w.iter().map(|x|x*x).sum::<i128>();
                let mut f=vec![0i128;l as usize];
                for &x in &a{for (j,&z) in w.iter().enumerate(){f[x+j]+=z;}}
                let energy=f.iter().map(|x|x*x).sum::<i128>();
                let missing=2*(1..h).filter(|d|!diffs.contains(d)).map(|d|(0..h-d).map(|j|w[j]*w[j+d]).sum::<i128>()).sum::<i128>();
                assert_eq!(energy+missing,mass*mass+(k-1)*q);
                assert_eq!(f.iter().sum::<i128>(),k*mass);
                let v=f.iter().map(|&x|(l*x-k*mass).pow(2)).sum::<i128>();
                assert_eq!(l*k*k*mass*mass+v+l*l*missing,l*l*(mass*mass+(k-1)*q));
                assert!(mass*mass<=h as i128*q);
            }
        }
    }
    #[test]
    fn uniform_relaxation_exact_square(){
        for n in 2..=30i128{for k in 2..=15i128{for h in 1..=20i128{
            let b=(n-1)*(k-1);
            let x=h*h+b;
            assert!(x*x>=4*h*h*b);
            assert_eq!(h*(n+h-1)*(1*k-1+h),h*(h*(n+k-2)+h*h+b));
        }}}
    }
}

#[cfg(test)]
mod cyclic_slack_tests{
    use super::arc_counts;
    #[test]
    fn cyclic_slack_identity_and_deficit(){
        for m in 3..=11usize{
            for mask in 1..(1usize<<m){
                let a:Vec<_>=(0..m).filter(|&i|mask>>i&1!=0).collect();
                let k=a.len();if k<2{continue;}
                let mut d=vec![0usize;m];
                for &x in &a{for &y in &a{if x!=y{d[(x+m-y)%m]+=1;}}}
                if d.iter().any(|&x|x>1){continue;}
                let slack=m-1-k*(k-1);
                let (mi,ki,si)=(m as i128,k as i128,slack as i128);
                for r in 0..=m{
                    let ri=r as i128;let xs=arc_counts(&a,m,r);
                    let missing:i128=(1..m).filter(|&j|d[j]==0).map(|j|
                        (0..r).filter(|&x|(x+m-j)%m<r).count() as i128
                    ).sum();
                    let ss:i128=xs.iter().map(|&x|(mi*x as i128-ki*ri).pow(2)).sum();
                    assert_eq!(ss,mi*(ki-1)*ri*(mi-ri)+mi*si*ri*ri-mi*mi*missing);
                    for &x in &xs{
                        let delta=ki*ri-mi*x as i128;
                        if delta>0{
                            assert!(4*delta.pow(3)<=27*ki*((ki-1)*ri*mi*mi+si*ri*ri*mi));
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn interval_cyclic_collision_accounting(){
        for n in 2..=10usize{
            for mask in 1..(1usize<<n){
                let a:Vec<_>=(0..n).filter(|&i|mask>>i&1!=0).collect();
                let k=a.len();let mut pos=vec![false;n];let mut sidon=true;
                for (i,&x) in a.iter().enumerate(){for &y in &a[..i]{
                    if pos[x-y]{sidon=false;}pos[x-y]=true;
                }}
                if !sidon{continue;}
                for m in n..=2*n{
                    let mut d=vec![0usize;m];
                    for &x in &a{for &y in &a{if x!=y{d[(x+m-y)%m]+=1;}}}
                    let collisions=(1..m).filter(|&j|pos.get(j)==Some(&true)&&pos.get(m-j)==Some(&true)).count();
                    assert_eq!(d.iter().filter(|&&x|x==2).count(),collisions);
                    assert!(d.iter().all(|&x|x<=2));
                    let holes=d[1..].iter().filter(|&&x|x==0).count();
                    assert_eq!(holes+k*(k-1),m-1+collisions);
                }
            }
        }
    }
}

#[cfg(test)]
mod collision_average_tests {
    #[test]
    fn exact_convolution_counts_modular_collisions(){
        for n in 2..=11usize {
            for mask in 1..(1usize<<n) {
                let a:Vec<_>=(0..n).filter(|&i|mask>>i&1!=0).collect();
                let mut d=vec![0usize;n];let mut sidon=true;
                for (i,&x) in a.iter().enumerate(){for &y in &a[..i]{
                    d[x-y]+=1;if d[x-y]>1{sidon=false;}
                }}
                if !sidon{continue;}
                let mut conv=vec![0usize;2*n-1];
                for i in 1..n{for j in 1..n{conv[i+j]+=d[i]*d[j];}}
                assert_eq!(conv.iter().sum::<usize>(),d.iter().sum::<usize>().pow(2));
                for m in n..2*n-1 {
                    let mut residues=vec![0usize;m];
                    for &x in &a{for &y in &a{if x!=y{residues[(x+m-y)%m]+=1;}}}
                    assert_eq!(conv[m],residues.iter().filter(|&&v|v==2).count());
                }
            }
        }
    }
}
