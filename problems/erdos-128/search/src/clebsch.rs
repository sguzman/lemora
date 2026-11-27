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

/* Doubled half mass permits exact fractional witnesses for odd totals.
   For each matching edge fill the larger endpoint first; extra mass
   has constant marginal cost equal to its capacity. */
fn optimized_side(w:&[u64;16])->Option<u128>{
    let n=w.iter().map(|&x|u128::from(x)).sum::<u128>();
    let mut best=None;
    for (g,m) in GENS.into_iter().zip(MASKS){
        for side in 0..2{
            let mut pairs=vec![];
            for i in 0..16{
                if parity(i&m)==side&&i<(i^g){
                    let a=u128::from(w[i].max(w[i^g]));
                    let b=u128::from(w[i].min(w[i^g]));
                    pairs.push((a,b));
                }
            }
            let s=pairs.iter().map(|&(a,b)|a+b).sum::<u128>();
            if 2*s<n{continue;}
            let free=pairs.iter().map(|&(a,_)|2*a).sum::<u128>();
            let mut r=n.saturating_sub(free);
            let mut q=0;
            pairs.sort_unstable();
            for (a,b) in pairs{
                let t=r.min(2*b);
                r-=t;q+=a*t;
            }
            assert_eq!(r,0);
            // q = twice the original edge cost.
            best=Some(best.map_or(q,|x:u128|x.min(q)));
        }
    }
    best
}
#[test]
fn reproduce_sparse_screen(){
    let g=graph();
    let independent:Vec<_>=(0..65536u64).filter(|&m|g.count(m)==0).collect();
    let mut seed=17u32;
    fn rand(seed:&mut u32,n:u32)->u64{
        *seed=seed.wrapping_mul(1664525).wrapping_add(1013904223);
        u64::from((*seed>>8)%n)
    }
    let mut uniform=0;let mut improved=0;let mut known=0;
    for _ in 0..10000{
        let w:[u64;16]=std::array::from_fn(|_|if rand(&mut seed,2)!=0{0}else{rand(&mut seed,100)});
        let n=w.iter().sum::<u64>();
        assert!(n>0);
        let q=optimized_side(&w).unwrap();
        assert!(25*q<=u128::from(n).pow(2));
        improved+=1;
        if !sides(&w).is_empty(){uniform+=1;}else{
            let alpha=independent.iter().map(|&m|(0..16).filter(|&i|m&(1<<i)!=0).map(|i|w[i]).sum::<u64>()).max().unwrap();
            assert!(5*alpha>=2*n);
            known+=1;
        }
    }
    assert_eq!((uniform,improved,known),(9993,10000,7));
}
#[test]
fn matching_pair_formula_exhaustive(){
    for a in 0..=10u64{for b in 0..=a{for m in 0..=a+b{
        let brute=(0..=a).filter(|&x|x<=m&&m-x<=b).map(|x|x*(m-x)).min().unwrap();
        assert_eq!(brute,a*m.saturating_sub(a));
    }}}
}

#[test]
fn adversarial_matching_side_failure(){
    let g=graph();
    let w=[24,0,14,4,4,0,0,8,20,2,27,26,0,2,4,26];
    let n=w.iter().sum::<u64>();
    assert_eq!(n,161);
    let alpha=(0..65536u64).filter(|&m|g.count(m)==0)
        .map(|m|(0..16).filter(|&i|m&(1<<i)!=0).map(|i|w[i]).sum::<u64>())
        .max().unwrap();
    assert_eq!(alpha,64);
    assert!(5*alpha<2*n);
    assert_eq!(super::weighted::cost(&g,&w),4884);
    let q=optimized_side(&w).unwrap();
    assert_eq!(q,1049);
    assert!(25*q>u128::from(n).pow(2));
    let doubled=w.map(|x|2*x);
    let optimum=super::weighted::minimum(&g,&doubled).unwrap();
    assert_eq!(optimum.edges,1548);
    assert_eq!(optimum.selected.iter().sum::<u64>(),n);
    assert!(optimum.selected.iter().zip(doubled).all(|(&x,y)|x<=y));
    assert!(50*optimum.edges<=4*n*n);
    let witness=[5,0,28,0,8,0,0,16,40,0,0,52,0,4,8,0];
    assert_eq!(witness.iter().sum::<u64>(),n);
    assert!(witness.iter().zip(doubled).all(|(&x,y)|x<=y));
    assert_eq!(super::weighted::cost(&g,&witness),1548);
}
