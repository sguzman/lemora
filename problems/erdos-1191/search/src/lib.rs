#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    fn sidon(a: &[i64]) -> bool {
        let mut d = BTreeSet::new();
        for (i,&x) in a.iter().enumerate() {
            for &y in &a[..i] { if !d.insert(x-y) { return false; } }
        }
        true
    }
    fn energy(a: &[i64], h: i64, tmax: i64, r: i64) -> (i64,i64,i64,i64) {
        let (mut total,mut sq,mut same,mut var)=(0,0,0,0);
        for t in 0..tmax {
            let mut counts=vec![0i64;r as usize];
            for &x in a { if t<x && x<=t+h { counts[x.rem_euclid(r) as usize]+=1; } }
            let n:i64=counts.iter().sum();
            let s:i64=counts.iter().map(|x|x*x).sum();
            total+=n; sq+=n*n; same+=s; var+=r*s-n*n;
        }
        (total,sq,same,var)
    }
    fn pair_energy(a:&[i64],h:i64,tmax:i64,r:i64)->i64{
        let mut z=0;
        for (i,&x) in a.iter().enumerate(){
            for &y in &a[..i] {
                if (x-y)%r!=0 {continue;}
                let lo=0.max(x-h);
                let hi=(tmax-1).min(y-1);
                z+=2*(hi-lo+1).max(0);
            }
        }
        z
    }
    #[test]
    fn exhaustive_residue_energy(){
        let mut accepted=0;
        for mask in 0..(1u32<<12){
            let a:Vec<i64>=(1..=12).filter(|&i|mask&(1<<(i-1))!=0).collect();
            if !sidon(&a){continue;}
            accepted+=1;
            for h in 1..=15 {
                for tmax in [1,6,15] {
                    for r in 1..=7 {
                        let (n,sq,same,var)=energy(&a,h,tmax,r);
                        assert_eq!(sq-n,pair_energy(&a,h,tmax,1));
                        assert_eq!(same-n,pair_energy(&a,h,tmax,r));
                        let cap:i64=2*(1..h).filter(|d|d%r==0).map(|d|h-d).sum::<i64>();
                        assert!(same-n<=cap);
                        assert!(r*cap<=h*h);
                        assert!(var>=0);
                        assert_eq!(sq+var,r*same);
                        assert!(sq+var<=h*h+r*n);
                        assert!(sq-n<=h*(h-1));
                    }
                }
            }
        }
        assert!(accepted>100);
    }
    #[test]
    fn non_sidon_detected(){
        assert!(!sidon(&[1,2,3]));
        let (_,sq,same,var)=energy(&[1,2,3],2,4,2);
        assert_eq!(sq+var,2*same);
    }
    #[test]
    fn complete_window_pair_weight(){
        let a=[20,21,24,30];
        assert!(sidon(&a));
        for h in 1..=16 {
            let expected=2*(0..a.len()).flat_map(|i|(0..i).map(move |j|(h-(a[i]-a[j])).max(0))).sum::<i64>();
            assert_eq!(pair_energy(&a,h,40,1),expected);
        }
    }
}

#[cfg(test)]
mod localization_tests {
    fn window_pairs(a:&[i64],h:i64,l:i64,u:i64)->i64{
        (l..u).map(|t|{
            let n=a.iter().filter(|&&x|t<x&&x<=t+h).count() as i64;
            n*(n-1)
        }).sum()
    }
    fn endpoint_weight(a:&[i64],h:i64,l:i64,u:i64)->i64{
        let mut s=0;
        for (i,&x) in a.iter().enumerate(){
            for &b in &a[..i]{
                if l<=b&&b<u {s+=2*(h-(x-b)).max(0);}
            }
        }
        s
    }
    #[test]
    fn interval_squeeze(){
        for mask in 0..(1u32<<8){
            let a:Vec<i64>=(1..=8).filter(|&i|mask&(1<<(i-1))!=0).collect();
            for h in 1..=5{
                for l in 0..=9{
                    for u in l..=10{
                        let w=endpoint_weight(&a,h,l,u);
                        assert!(window_pairs(&a,h,l,u-h)<=w);
                        assert!(w<=window_pairs(&a,h,l-h,u));
                    }
                }
            }
        }
    }
    #[test]
    fn triangular_inversion(){
        for mask in 0..(1u32<<10){
            let a:Vec<i64>=(1..=10).filter(|&i|mask&(1<<(i-1))!=0).collect();
            for (l,u) in [(0,11),(2,5),(5,9)]{
                for d in 1..=10{
                    let mut count=0;
                    for (i,&x) in a.iter().enumerate(){
                        for &b in &a[..i]{
                            if l<=b&&b<u&&x-b==d{count+=1;}
                        }
                    }
                    assert_eq!(endpoint_weight(&a,d+1,l,u)-2*endpoint_weight(&a,d,l,u)+endpoint_weight(&a,d-1,l,u),2*count);
                }
            }
        }
    }
}

#[cfg(test)]
mod triangle_tests {
    use std::collections::{BTreeMap,BTreeSet};
    #[test]
    fn incidence_and_endpoint_consistency(){
        for mask in 0..(1u32<<10){
            let a:Vec<i64>=(1..=10).filter(|&i|mask&(1<<(i-1))!=0).collect();
            let mut endpoints=BTreeMap::new();
            let mut sidon=true;
            for (i,&x) in a.iter().enumerate(){
                for &b in &a[..i]{
                    if endpoints.insert(x-b,b).is_some(){sidon=false;}
                }
            }
            if !sidon{continue;}
            for h in 1..=5{
                let mut seen=BTreeSet::new();
                let mut incidence=0;
                for t in -5..=10{
                    for &x in &a{
                        if !(t<x&&x<=t+h){continue;}
                        for &y in &a{
                            if !(t+2*h<y&&y<=t+3*h){continue;}
                            for &z in &a{
                                if !(t+4*h<z&&z<=t+5*h){continue;}
                                incidence+=1;
                                seen.insert((x,y,z));
                                let (d,e)=(y-x,z-y);
                                assert!(d>=h&&e>=h&&d+e<=5*h&&d!=e);
                                assert_eq!(endpoints.get(&d),Some(&x));
                                assert_eq!(endpoints.get(&e),Some(&y));
                                assert_eq!(endpoints.get(&(d+e)),Some(&x));
                            }
                        }
                    }
                }
                assert!(incidence<=h*seen.len() as i64);
            }
            let mut direct=BTreeSet::new();
            for (i,&z) in a.iter().enumerate(){
                for (j,&y) in a[..i].iter().enumerate(){
                    for &x in &a[..j]{direct.insert((x,y,z));}
                }
            }
            let mut reconstructed=BTreeSet::new();
            for (&d,&b) in &endpoints{
                for (&e,&b2) in &endpoints{
                    if d!=e&&b2==b+d&&endpoints.get(&(d+e))==Some(&b){
                        reconstructed.insert((b,b+d,b+d+e));
                    }
                }
            }
            assert_eq!(direct,reconstructed);
        }
    }
}

#[cfg(test)]
mod clique_tests {
    fn choose(n:usize,k:usize)->usize{
        if k>n{return 0;}
        (0..k).fold(1usize,|a,i|a*(n-i)/(i+1))
    }
    #[test]
    fn expanded_window_incidence(){
        for mask in 0..(1u32<<8){
            let a:Vec<i64>=(1..=8).filter(|&i|mask&(1<<(i-1))!=0).collect();
            for h in 1..=4{
                let k=3*h;
                for m in 3..=4{
                    for (l,u) in [(1,5),(3,9)]{
                        let mut count=0;
                        for s in 0..(1usize<<a.len()){
                            if s.count_ones() as usize!=m{continue;}
                            let b:Vec<i64>=a.iter().enumerate().filter(|(i,_)|s&(1<<i)!=0).map(|(_,x)|*x).collect();
                            if l<=b[0]&&b[0]<u&&b[m-1]-b[0]<=2*h{count+=1;}
                        }
                        let incidences:usize=(l-k..u).map(|t|choose(a.iter().filter(|&&x|t<x&&x<=t+k).count(),m)).sum();
                        assert!(h as usize*count<=incidences);
                    }
                }
            }
        }
    }
}
