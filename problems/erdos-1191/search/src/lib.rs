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
