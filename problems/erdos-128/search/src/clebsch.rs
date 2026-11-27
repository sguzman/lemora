//! Clebsch matching-half certificates. Five Cayley generators, ten sides.
use super::Graph;
const GENS:[usize;5]=[1,2,4,8,15];
const MASKS:[usize;5]=[14,13,11,7,15];
fn graph()->Graph{
    let mut edges=vec![];
    for i in 0..16{for j in i+1..16{if GENS.contains(&(i^j)){edges.push((i,j));}}}
    Graph::new(16,&edges).unwrap()
}
fn parity(x:usize)->u32{x.count_ones()%2}
fn sides(w:&[u64;16])->Vec<(usize,u32,u128,u128)>{
    let n:u128=w.iter().map(|&x|u128::from(x)).sum();
    let mut out=vec![];
    for (g,m) in GENS.into_iter().zip(MASKS){
        for b in 0..2{
            let mut s=0u128;let mut q=0u128;
            for i in 0..16{
                if parity(i&m)!=b{continue;}
                s+=u128::from(w[i]);
                if i<(i^g){q+=u128::from(w[i])*u128::from(w[i^g]);}
            }
            if 2*s>=n&&25*q<=2*s*s{out.push((g,b,s,q));}
        }
    }
    out
}
#[test]
fn matching_partitions_and_prior_art_boundary(){
    let g=graph();
    assert!(!g.triangle());
    for (h,m) in GENS.into_iter().zip(MASKS){
        for j in GENS{assert_eq!(parity(j&m),u32::from(j!=h));}
        for i in 0..16{
            let same:Vec<_>=(0..16).filter(|&j|g.adj[i]&(1<<j)!=0&&parity(i&m)==parity(j&m)).collect();
            assert_eq!(same,vec![i^h]);
        }
    }
    assert_eq!(sides(&[1;16]).len(),10);
    let w=[2,4,8,5,10,5,14,15,10,10,14,15,1,3,10,7];
    let mut alpha=0;let mut independent=0;
    for mask in 0..65536u64{
        if g.count(mask)!=0{continue;}
        independent+=1;
        alpha=alpha.max((0..16).filter(|&i|mask&(1<<i)!=0).map(|i|w[i]).sum::<u64>());
    }
    assert_eq!(independent,393);
    assert_eq!(alpha,53);
    assert_eq!(w.iter().sum::<u64>(),133);
    assert_eq!(super::weighted::cost(&g,&w),2885);
    assert!(sides(&w).contains(&(4,0,69,265)));
}
#[test]
fn criterion_is_not_universal(){
    let w=[0,10,0,0,0,70,0,51,5,0,62,90,0,0,0,90];
    assert!(sides(&w).is_empty());
}
