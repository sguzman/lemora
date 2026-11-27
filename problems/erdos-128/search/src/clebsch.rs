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

fn degree_valid(g:&Graph,m:u64,d:u32)->bool{
    (0..16).all(|i|m&(1<<i)==0||(m&g.adj[i]).count_ones()<=d)
}
fn maximal_supports(g:&Graph,d:u32)->(usize,Vec<u64>){
    let valid:Vec<_>=(0..65536u64).map(|m|degree_valid(g,m,d)).collect();
    let maximal=(0..65536u64).filter(|&m|valid[m as usize]&&
        (0..16).all(|i|m&(1<<i)!=0||!valid[(m|(1<<i)) as usize])).collect();
    (valid.iter().filter(|&&b|b).count(),maximal)
}
#[test]
fn classify_low_degree_supports(){
    let g=graph();
    let (n,s)=maximal_supports(&g,1);
    assert_eq!((n,s.len()),(2143,26));
    let mut expected=vec![];
    for m in MASKS{for b in 0..2{
        expected.push((0..16).filter(|&i|parity(i&m)==b).fold(0u64,|s,i|s|(1<<i)));
    }}
    // The remaining maximal degree-one supports are open neighborhoods.
    expected.extend(g.adj.iter().copied());
    expected.sort_unstable();expected.dedup();
    assert_eq!(s,expected);
    let (n,s)=maximal_supports(&g,2);
    assert_eq!((n,s.len()),(8007,322));
    assert_eq!([4,6,8].map(|k|s.iter().filter(|m|m.count_ones()==k).count()),[40,192,90]);
    // Every edge's compatible vertices lie in its matching parity side.
    for (h,m) in GENS.into_iter().zip(MASKS){
        for i in 0..16{
            let j=i^h;
            let side=(0..16).filter(|&u|parity(u&m)==parity(i&m))
                .fold(0u64,|s,u|s|(1<<u));
            assert_eq!(side,((!(g.adj[i]|g.adj[j]))&65535)|(1<<i)|(1<<j));
        }
    }
}
#[test]
fn degree_two_support_recovers_adversarial_case(){
    let g=graph();
    let w=[24,0,14,4,4,0,0,8,20,2,27,26,0,2,4,26].map(|x|2*x);
    let n=161;
    let (_,supports)=maximal_supports(&g,2);
    let mut best=u64::MAX;
    for s in supports{
        let cap:Vec<u64>=(0..16).map(|i|if s&(1<<i)!=0{w[i]}else{0}).collect();
        // Sum of capacities need not equal original total; enumerate a
        // fixed target n explicitly, not half the restricted total.
        if cap.iter().sum::<u64>()<n{continue;}
        let mut m=s;
        loop{
            let mut x:Vec<u64>=(0..16).map(|i|if m&(1<<i)!=0{cap[i]}else{0}).collect();
            let used=x.iter().sum::<u64>();
            if used<=n{
                let rem=n-used;
                if rem==0{best=best.min(super::weighted::cost(&g,&x));}
                else{for i in 0..16{
                    if m&(1<<i)==0&&rem<=cap[i]{
                        x[i]=rem;best=best.min(super::weighted::cost(&g,&x));x[i]=0;
                    }
                }}
            }
            if m==0{break;}
            m=(m-1)&s;
        }
    }
    assert_eq!(best,1636);
    let x=[13,0,28,0,0,0,0,16,40,0,0,52,0,4,8,0];
    let support=x.iter().enumerate().filter(|(_,v)|**v>0)
        .fold(0u64,|s,(i,_)|s|(1<<i));
    assert!(degree_valid(&g,support,2));
    assert_eq!(x.iter().sum::<u64>(),n);
    assert!(x.iter().zip(w).all(|(&v,c)|v<=c));
    assert_eq!(super::weighted::cost(&g,&x),best);
    assert!(50*best<=4*n*n);
}

struct DegreeTwoPlan{ masks:Vec<u64>, extensions:Vec<Vec<usize>> }
impl DegreeTwoPlan{
    fn new(g:&Graph)->Self{
        let valid:Vec<_>=(0..65536u64).map(|m|degree_valid(g,m,2)).collect();
        let masks:Vec<_>=(0..65536u64).filter(|&m|valid[m as usize]).collect();
        let extensions=masks.iter().map(|&m|(0..16).filter(|&i|
            m&(1<<i)==0&&valid[(m|(1<<i)) as usize]).collect()).collect();
        Self{masks,extensions}
    }
    // Input bounded by 1e6 per part. Output cost in doubled-capacity units.
    fn minimum(&self,g:&Graph,w:&[u64;16])->Option<u64>{
        assert!(w.iter().all(|&x|x<=1_000_000));
        let n=w.iter().sum::<u64>();
        let mut mass=vec![0u64;65536];
        let mut cost=vec![0u64;65536];
        let mut best=u64::MAX;
        for (&m,ext) in self.masks.iter().zip(&self.extensions){
            let z=m as usize;
            if m!=0{
                let i=m.trailing_zeros() as usize;
                let p=m&(m-1);
                mass[z]=mass[p as usize]+2*w[i];
                cost[z]=cost[p as usize]+2*w[i]*mass[(p&g.adj[i]) as usize];
            }
            if mass[z]>n||cost[z]>=best{continue;}
            let r=n-mass[z];
            if r==0{best=best.min(cost[z]);continue;}
            for &i in ext{
                if 2*w[i]>=r{
                    best=best.min(cost[z]+r*mass[(m&g.adj[i]) as usize]);
                }
            }
        }
        (best!=u64::MAX).then_some(best)
    }
}
#[test]
fn degree_two_parametric_search(){
    let g=graph();
    let plan=DegreeTwoPlan::new(&g);
    assert_eq!(plan.masks.len(),8007);
    assert_eq!(plan.extensions.iter().map(Vec::len).sum::<usize>(),40688);
    assert_eq!(plan.minimum(&g,&[24,0,14,4,4,0,0,8,20,2,27,26,0,2,4,26]),Some(1636));
    let mut seed=512u32;
    fn rand(seed:&mut u32,n:u32)->u64{
        *seed=seed.wrapping_mul(1664525).wrapping_add(1013904223);
        u64::from((*seed>>8)%n)
    }
    let mut top=(0u64,1u64);
    for _ in 0..16{
        let mut w:[u64;16]=std::array::from_fn(|_|1+rand(&mut seed,20));
        let n=w.iter().sum::<u64>();
        let mut q=plan.minimum(&g,&w).unwrap();
        for _ in 0..200{
            let mut u=w;
            let a=rand(&mut seed,16) as usize;
            let b=rand(&mut seed,16) as usize;
            let d=u[a].min(1+rand(&mut seed,8));
            u[a]-=d;u[b]+=d;
            let t=plan.minimum(&g,&u).unwrap();
            assert!(50*t<=4*n*n);
            if t*top.1>top.0*n*n{top=(t,n*n);}
            if t>=q||rand(&mut seed,1000)<3{w=u;q=t;}
        }
    }
    assert_eq!(top,(2030,171*171));
}

#[test]
fn clebsch_range_certificate(){
    let mut seed=991u32;
    for a in 1..=8u64{
        let b=11*a/4;
        assert!(25*(a+b).pow(2)<=128*a*b);
        for _ in 0..256{
            let w:[u64;16]=std::array::from_fn(|_|{
                seed=seed.wrapping_mul(1664525).wrapping_add(1013904223);
                a+u64::from(seed>>8)%(b-a+1)
            });
            // One side per direction is heavy, and every heavy side passes.
            assert!(sides(&w).len()>=5);
        }
    }
}
