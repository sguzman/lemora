//! Small exact controls, not a Ramsey record search.
#[cfg(test)]
mod tests {
    fn graph(n: usize, mask: u64) -> Vec<u64> {
        let mut a = vec![0; n];
        let mut bit = 0;
        for i in 0..n {
            for j in i+1..n {
                if mask & (1 << bit) != 0 {
                    a[i] |= 1 << j;
                    a[j] |= 1 << i;
                }
                bit += 1;
            }
        }
        a
    }
    fn adjacent(a: &[u64], u: usize, v: usize) -> bool {
        a[u] & (1 << v) != 0
    }
    fn c4_by_walk(a: &[u64]) -> bool {
        let n = a.len();
        for u in 0..n {
            for v in 0..n {
                for w in 0..n {
                    for x in 0..n {
                        if u != v && u != w && u != x && v != w && v != x && w != x
                            && adjacent(a,u,v) && adjacent(a,v,w)
                            && adjacent(a,w,x) && adjacent(a,x,u) { return true; }
                    }
                }
            }
        }
        false
    }
    fn c4_by_codegree(a: &[u64]) -> bool {
        (0..a.len()).any(|i| (i+1..a.len()).any(|j| (a[i]&a[j]).count_ones()>1))
    }
    fn alpha(a: &[u64], allowed: u64) -> u32 {
        let mut best = 0;
        let mut t = allowed;
        loop {
            if t.count_ones()>best && (0..a.len()).all(|v| t & (1<<v)==0 || a[v]&t==0) {
                best=t.count_ones();
            }
            if t==0 {break;}
            t=(t-1)&allowed;
        }
        best
    }
    fn choose2(n: u32) -> u32 { n*n.saturating_sub(1)/2 }
    #[test]
    fn exhaustive_structural_controls() {
        let mut checked=0;
        let mut free=0;
        for n in 1usize..=6 {
            for mask in 0..(1u64 << (n*(n-1)/2)) {
                let a=graph(n,mask);
                checked+=1;
                let c4=c4_by_walk(&a);
                assert_eq!(c4,c4_by_codegree(&a));
                if c4 {continue;}
                free+=1;
                let all=(1u64<<n)-1;
                let independence=alpha(&a,all);
                let delta=a.iter().map(|x|x.count_ones()).max().unwrap();
                assert!(a.iter().map(|x|choose2(x.count_ones())).sum::<u32>()<=choose2(n as u32));
                assert!(2*independence>=delta);
                assert!(independence*(delta+1)>=n as u32);
                for v in 0..n {
                    let neigh=a[v];
                    for u in 0..n {
                        if u!=v {assert!((a[u]&neigh).count_ones()<=1);}
                    }
                    assert!(2*alpha(&a,neigh)>=neigh.count_ones());
                }
                // Remove vertices with current degree < d, record their induced set.
                // Greedy reverse ordering colors that set with d colors.
                for d in 1..=n as u32 {
                    let mut core=all;
                    while let Some(v)=(0..n).find(|&v|core&(1<<v)!=0 && (a[v]&core).count_ones()<d) {
                        core &= !(1<<v);
                    }
                    let removed=all^core;
                    assert!(alpha(&a,removed)*d>=removed.count_ones());
                    assert!((0..n).all(|v|core&(1<<v)==0 || (a[v]&core).count_ones()>=d));
                }
                // Neighborhood union lower bound; centers excluded to get max degree <= k.
                for centers in 1..=all {
                    let k=centers.count_ones();
                    let mut union=0;
                    let mut degree_sum=0;
                    for v in 0..n {
                        if centers&(1<<v)!=0 {union|=a[v];degree_sum+=a[v].count_ones();}
                    }
                    assert!(union.count_ones()+choose2(k)>=degree_sum);
                    let outer=union&!centers;
                    for v in 0..n {
                        if outer&(1<<v)!=0 {assert!((a[v]&outer).count_ones()<=k);}
                    }
                    assert!(alpha(&a,outer)*(k+1)>=outer.count_ones());
                }
            }
        }
        assert_eq!(checked,33867);
        println!("checked {checked} labelled graphs; {free} C4-free");
    }
    #[test]
    fn chords_do_not_hide_cycles() {
        let k4=graph(4,63);
        assert!(c4_by_walk(&k4));
        assert!(c4_by_codegree(&k4));
        let triangle=graph(3,7);
        assert!(!c4_by_walk(&triangle));
        assert_eq!(alpha(&triangle,7),1);
    }

    #[test]
    fn maximum_independent_exchange_controls() {
        for n in 1usize..=6 {
            let all=(1u64<<n)-1;
            for mask in 0..(1u64<<(n*(n-1)/2)) {
                let a=graph(n,mask);
                if c4_by_codegree(&a) {continue;}
                let k=alpha(&a,all);
                for i in 1..=all {
                    if i.count_ones()!=k || alpha(&a,i)!=k {continue;}
                    for r in 1..=k {
                        let mut b=0u64;
                        for v in 0..n {
                            if i&(1<<v)==0 && (a[v]&i).count_ones()==r {b|=1<<v;}
                        }
                        let m=b.count_ones();
                        let mut e0=0u32;
                        let mut e1=0u32;
                        for v in 0..n {
                            if b&(1<<v)==0 {continue;}
                            assert!((a[v]&b).count_ones()*r<=k);
                            for u in v+1..n {
                                if b&(1<<u)==0 || !adjacent(&a,v,u) {continue;}
                                match (a[v]&a[u]&i).count_ones() {
                                    0=>e0+=1,
                                    1=>e1+=1,
                                    _=>panic!("multiple shared I-neighbors"),
                                }
                            }
                        }
                        assert!(2*e1<=r*m);
                        assert!(2*r*(e0+e1)<=k*m);
                        if r==1 {assert!(m<=2*k);}
                        if r==2 {assert!(m*m<=4*k*k*k);}
                        let mut sub=i;
                        let mut sum_w=0u32;
                        let mut sum_e=0u32;
                        let mut sum_s=0u32;
                        loop {
                            let mut w=0u64;
                            for v in 0..n {
                                if b&(1<<v)!=0 && a[v]&i&!sub==0 {w|=1<<v;}
                            }
                            let edges=(0..n).filter(|&v|w&(1<<v)!=0)
                                .map(|v|(a[v]&w).count_ones()).sum::<u32>()/2;
                            assert!(alpha(&a,w)<=sub.count_ones());
                            assert!(w.count_ones()<=sub.count_ones()+edges);
                            sum_w+=w.count_ones();sum_e+=edges;sum_s+=sub.count_ones();
                            if sub==0 {break;}
                            sub=(sub-1)&i;
                        }
                        assert_eq!(sum_w,m*(1u32<<(k-r)));
                        let mut expected_edges=0;
                        if e0>0 {assert!(k>=2*r);expected_edges+=e0*(1u32<<(k-2*r));}
                        if e1>0 {assert!(k+1>=2*r);expected_edges+=e1*(1u32<<(k+1-2*r));}
                        assert_eq!(sum_e,expected_edges);
                        assert_eq!(sum_s,k*(1u32<<(k-1)));
                        assert!(sum_w<=sum_e+sum_s);
                    }
                }
            }
        }
    }

    #[test]
    fn mixed_exchange_exact_half_sampling() {
        for n in 1usize..=6 {
            let all=(1u64<<n)-1;
            for mask in 0..(1u64<<(n*(n-1)/2)) {
                let a=graph(n,mask);
                if c4_by_codegree(&a) {continue;}
                let k=alpha(&a,all);
                for i in 1..=all {
                    if i.count_ones()!=k || alpha(&a,i)!=k {continue;}
                    let b=all^i;
                    let mut expected_w=0u32;
                    let mut expected_e=0u32;
                    for v in 0..n {
                        if b&(1<<v)==0 {continue;}
                        let av=a[v]&i;
                        let r=av.count_ones();
                        assert!(r>=1);
                        expected_w+=1u32<<(k-r);
                        let mut weighted_degree=0;
                        for u in 0..n {
                            if b&(1<<u)==0 || !adjacent(&a,v,u) {continue;}
                            weighted_degree+=(a[u]&i).count_ones();
                            if u>v {
                                expected_e+=1u32<<(k-(av|(a[u]&i)).count_ones());
                            }
                        }
                        assert!(weighted_degree<=k);
                    }
                    let mut sub=i;
                    let (mut total_w,mut total_e,mut total_s)=(0u32,0u32,0u32);
                    loop {
                        let mut w=0u64;
                        for v in 0..n {
                            if b&(1<<v)!=0 && a[v]&i&!sub==0 {w|=1<<v;}
                        }
                        total_w+=w.count_ones();
                        total_e+=(0..n).filter(|&v|w&(1<<v)!=0)
                            .map(|v|(a[v]&w).count_ones()).sum::<u32>()/2;
                        total_s+=sub.count_ones();
                        assert!(alpha(&a,w)<=sub.count_ones());
                        if sub==0 {break;}
                        sub=(sub-1)&i;
                    }
                    assert_eq!(total_w,expected_w);
                    assert_eq!(total_e,expected_e);
                    assert!(total_w<=total_s+total_e);
                }
            }
        }
    }
    #[test]
    fn aggregate_relaxation_family() {
        for r in 4u32..=30 {
            let rr=r as u128;
            let k=rr*(1u128<<r);
            let m=1u128<<(2*r-2);
            let d=1u128<<(r-2);
            assert_eq!(4*rr*rr*m,k*k);
            assert!(m*rr*(rr-1)<=k*(k-1));
            assert!(d*rr<=k);
            assert_eq!((m*d)%2,0);
            assert!(d<m);
            assert!(d*(d-1)<=m-1);
            // Integer consequences of the two all-p threshold arguments.
            assert!((1u128<<(r+2))<=k);
            assert!(2*m<=k*d);
            assert!((1u128<<(r+1))<=k);
        }
    }

    // Exact include/exclude search, with a matching upper bound and explicit cap.
    fn maximum_independent(a: &[u64], cap: u64) -> Option<(u64,u64)> {
        fn visit(a:&[u64], rem:u64, chosen:u64, best:&mut u64, nodes:&mut u64, cap:u64)->bool {
            *nodes+=1;
            if *nodes>cap {return false;}
            if chosen.count_ones()+rem.count_ones()<=best.count_ones(){return true;}
            let mut unmatched=rem;
            let mut pairs=0;
            while unmatched!=0 {
                let v=unmatched.trailing_zeros() as usize;
                unmatched&=!(1<<v);
                let nb=a[v]&unmatched;
                if nb!=0 {
                    unmatched&=!(1<<nb.trailing_zeros());
                    pairs+=1;
                }
            }
            if chosen.count_ones()+rem.count_ones()-pairs<=best.count_ones(){return true;}
            let pivot=(0..a.len()).filter(|&v|rem&(1<<v)!=0)
                .max_by_key(|&v|(a[v]&rem).count_ones());
            match pivot {
                None=>{if chosen.count_ones()>best.count_ones(){*best=chosen;} true}
                Some(v) if a[v]&rem==0=>{
                    let cand=chosen|rem;
                    if cand.count_ones()>best.count_ones(){*best=cand;}
                    true
                }
                Some(v)=>{
                    let bit=1u64<<v;
                    visit(a,rem&!bit&!a[v],chosen|bit,best,nodes,cap)
                        && visit(a,rem&!bit,chosen,best,nodes,cap)
                }
            }
        }
        let mut best=0;
        let mut nodes=0;
        let all=(1u64<<a.len())-1;
        if visit(a,all,0,&mut best,&mut nodes,cap){Some((best,nodes))}else{None}
    }
    fn polarity(q:u32)->Vec<u64>{
        let mut pts=Vec::new();
        for x in 0..q {for y in 0..q {pts.push([1,x,y]);}}
        for y in 0..q {pts.push([0,1,y]);}
        pts.push([0,0,1]);
        let mut a=vec![0u64;pts.len()];
        for i in 0..pts.len(){
            for j in i+1..pts.len(){
                let dot=(0..3).map(|k|pts[i][k]*pts[j][k]).sum::<u32>();
                if dot%q==0 {a[i]|=1<<j;a[j]|=1<<i;}
            }
        }
        a
    }
    #[test]
    fn polarity_and_local_incidence(){
        for q in [2,3,5]{
            let a=polarity(q);
            let n=a.len();
            assert_eq!(n as u32,q*q+q+1);
            assert!(!c4_by_codegree(&a));
            assert!(a.iter().all(|x|x.count_ones()==q||x.count_ones()==q+1));
            let (i,nodes)=maximum_independent(&a,2_000_000).expect("exact search cap");
            assert!((0..n).all(|v|i&(1<<v)==0 || a[v]&i==0));
            if n<=13 {assert_eq!(i.count_ones(),alpha(&a,(1<<n)-1));}
            let b=((1u64<<n)-1)^i;
            for center in 0..n{
                if i&(1<<center)==0{continue;}
                let bi=a[center]&b;
                let sum=(0..n).filter(|&v|bi&(1<<v)!=0)
                    .map(|v|(a[v]&b).count_ones()).sum::<u32>();
                assert!(sum<=b.count_ones());
                for v in 0..n{
                    if b&(1<<v)!=0{assert!((a[v]&bi).count_ones()<=1);}
                }
            }
            println!("ER_{q}: n={n}, alpha={}, nodes={nodes}",i.count_ones());
        }
    }
    #[test]
    fn nonuniform_exchange_controls(){
        for n in 1usize..=6 {
            let all=(1u64<<n)-1;
            for mask in 0..(1u64<<(n*(n-1)/2)){
                let a=graph(n,mask);
                if c4_by_codegree(&a){continue;}
                let (i,_)=maximum_independent(&a,10000).unwrap();
                assert_eq!(i.count_ones(),alpha(&a,all));
                let b=all^i;
                let weight=|sub:u64| -> u64 {
                    (0..n).filter(|&v|i&(1<<v)!=0).map(|v|{
                        let p=if v%2==0{1}else{3};
                        if sub&(1<<v)!=0{p}else{4-p}
                    }).product()
                };
                let mass=|required:u64| -> u64 {
                    (0..n).filter(|&v|i&(1<<v)!=0).map(|v|{
                        if required&(1<<v)==0{4}else if v%2==0{1}else{3}
                    }).product()
                };
                let mut ew=0;
                let mut ee=0;
                for v in 0..n{
                    if b&(1<<v)==0{continue;}
                    ew+=mass(a[v]&i);
                    for u in v+1..n{
                        if b&(1<<u)!=0&&adjacent(&a,v,u){ee+=mass((a[v]|a[u])&i);}
                    }
                }
                let mut sub=i;
                let (mut sw,mut se,mut ss)=(0u64,0u64,0u64);
                loop {
                    let mut w=0u64;
                    for v in 0..n{
                        if b&(1<<v)!=0&&a[v]&i&!sub==0{w|=1<<v;}
                    }
                    let e=(0..n).filter(|&v|w&(1<<v)!=0)
                        .map(|v|(a[v]&w).count_ones()).sum::<u32>()/2;
                    let z=weight(sub);
                    sw+=z*w.count_ones() as u64;
                    se+=z*e as u64;
                    ss+=z*sub.count_ones() as u64;
                    if sub==0{break;}
                    sub=(sub-1)&i;
                }
                assert_eq!(sw,ew);
                assert_eq!(se,ee);
                assert!(sw<=ss+se);
            }
        }
    }

    #[test]
    fn quadratic_isotropic_grid_controls() {
        for p in [3u32,5] {
            for n in [3u32,4] {
                let q=p.pow(n);
                let digits=|mut x:u32| -> Vec<u32> {
                    (0..n).map(|_|{let d=x%p;x/=p;d}).collect()
                };
                let vecs=(0..q).map(digits).collect::<Vec<_>>();
                // Every diagonal scalar form, including degenerate forms.
                for coeff in &vecs {
                    let value=|x:&[u32]| coeff.iter().zip(x)
                        .map(|(a,b)|a*b*b).sum::<u32>()%p;
                    let u=vecs.iter().skip(1).find(|u|value(u)==0)
                        .expect("isotropic vector in dimension >=3");
                    for t in 0..p {
                        let x=u.iter().map(|x|t*x%p).collect::<Vec<_>>();
                        assert_eq!(value(&x),0);
                    }
                }
                // Q(x)=(sum x_i^2,0,...,0); ell selects first coordinate.
                // One line suffices in dimensions 3 and 4.
                let u=vecs.iter().skip(1)
                    .find(|x|x.iter().map(|a|a*a).sum::<u32>()%p==0).unwrap();
                for t in 0..p {for s in 0..p {
                    let v=u.iter().map(|x|(t+s)*x%p).collect::<Vec<_>>();
                    assert_eq!(v.iter().map(|x|x*x).sum::<u32>()%p,0);
                }}
                // T={1,...,(p-1)/2}: exact certificate for every y+w.
                for y in 1..=(p-1)/2 {for w in 1..=(p-1)/2 {
                    assert_ne!((y+w)%p,0);
                }}
                let size=p*(q/p)*((p-1)/2);
                assert!(81u128*(size as u128).pow(4)>=(q as u128).pow(5));
            }
        }
    }
}
