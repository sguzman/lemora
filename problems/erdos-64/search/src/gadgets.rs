//! Reproduction of Garcia 2026, Lemma 3.2 gadget spectra.
use super::{Graph,Outcome};
fn h7_edges()->Vec<(usize,usize)>{
    // u,v,w,a,b,c,d = 0..6
    vec![(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)]
}
fn h15()->Graph{
    let mut e=h7_edges();
    e.extend(h7_edges().into_iter().map(|(i,j)|(i+7,j+7)));
    e.extend([(1,8),(2,14),(14,9)]);
    Graph::new(15,&e).unwrap()
}
fn interval(a:usize,b:usize)->u64{
    (a..=b).fold(0,|m,i|m|(1u64<<i))
}
#[test]
fn reproduce_standard_gadgets(){
    let g=Graph::new(7,&h7_edges()).unwrap();
    let h=h15();
    for (g,t,n) in [(&g,[0,1,2],7),(&h,[14,7,0],15)]{
        for i in 0..n{
            assert_eq!(g.adj[i].count_ones(),if t.contains(&i){2}else{3});
        }
        assert_eq!(g.search(10_000_000),Outcome::Absent);
        let (a,b,c)=if n==7{(2,3,6)}else{(3,5,14)};
        assert_eq!(g.terminal_lengths(t[0],t[1],10_000_000),Some(interval(a,c)));
        assert_eq!(g.terminal_lengths(t[0],t[2],10_000_000),Some(interval(a,c)));
        assert_eq!(g.terminal_lengths(t[1],t[2],10_000_000),Some(interval(b,c)));
    }
}
fn dyadic_in_interval(lo:u64,hi:u64)->Option<u64>{
    let mut p=4u64;
    while p<lo{p=p.checked_mul(2)?;}
    (p<=hi).then_some(p)
}
#[test]
fn h15_full_avoidance_impossible(){
    // l base edges, a visits using the special terminal u.
    // These intervals are exact by the window lemma and path spectra.
    for l in 3..=512u64{for a in 0..=l{
        let lo=6*l-2*a;
        let hi=15*l;
        assert!(hi>=2*lo);
        let p=dyadic_in_interval(lo,hi).unwrap();
        assert!(p>=lo&&p<=hi&&p.is_power_of_two());
    }}
}
#[test]
fn homogeneous_h7_sufficient_obstruction(){
    for l in 3..=512u64{for a in 0..=l{
        if 2*a>=l{
            let lo=4*l-a;
            let hi=7*l;
            assert!(hi>=2*lo);
            assert!(dyadic_in_interval(lo,hi).is_some());
        }
    }}
}

#[test]
fn mixed_gadget_window_bound(){
    // l7,l15 are counts of visits; a7,a15 count distinguished visits.
    for l7 in 0..=20u64{for l15 in 0..=20u64{
        let l=l7+l15;
        if l<3{continue;}
        for a7 in 0..=l7{for a15 in 0..=l15{
            if 2*(a7+a15)<l{continue;}
            let lo=4*l7-a7+6*l15-2*a15;
            let hi=7*l7+15*l15;
            assert!(hi>=2*lo);
            assert!(dyadic_in_interval(lo,hi).is_some());
        }}
    }}
}
#[test]
fn cycle_space_averaging_controls(){
    // K4, and K4 with one edge subdivided (a leaf block after
    // removal of a bridge). The latter has one degree-two vertex.
    let k4=vec![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
    let leaf=vec![(0,4),(4,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
    for (n,es) in [(4,k4),(5,leaf)]{
        let mut even=vec![];
        for mask in 0..(1u64<<es.len()){
            let mut parity=0u64;
            for (i,&(u,v)) in es.iter().enumerate(){
                if mask&(1<<i)!=0{parity^=(1<<u)|(1<<v);}
            }
            if parity==0{even.push(mask);}
        }
        for i in 0..es.len(){
            assert_eq!(2*even.iter().filter(|&&m|m&(1<<i)!=0).count(),even.len());
        }
        let ports:Vec<Vec<usize>>=(0..n).map(|v|{
            let mut p:Vec<_>=es.iter().enumerate().filter(|(_,e)|e.0==v||e.1==v)
                .map(|(i,_)|i).collect();
            if p.len()==2{p.push(es.len());} // missing port is bridge
            assert_eq!(p.len(),3);p
        }).collect();
        for mut orientation in 0..3usize.pow(n as u32){
            let choices:Vec<_>=ports.iter().map(|p|{
                let i=p[orientation%3];orientation/=3;i
            }).collect();
            let mut total=0i64;
            for &m in &even{
                let a=choices.iter().filter(|&&i|m&(1<<i)!=0).count() as i64;
                total+=2*a-i64::from(m.count_ones());
            }
            assert!(total>0);
        }
    }
}

#[test]
fn general_interval_scores(){
    let score=|a:i64,b:i64| b+1-2*(a+1);
    assert_eq!(3*score(0,0),-3);
    assert_eq!(3*score(1,2),-3);
    assert_eq!(2*score(2,6)+score(3,6),1);
    assert_eq!(2*score(3,14)+score(5,14),17);
    // K4 and the triangular prism: all local even patterns equally likely.
    for (n,es) in [(4,vec![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),
                   (6,vec![(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)])]{
        let mut patterns=vec![[0usize;8];n];
        let mut count=0;
        for mask in 0..(1u64<<es.len()){
            let mut parity=0u64;
            for (i,&(u,v)) in es.iter().enumerate(){
                if mask&(1<<i)!=0{parity^=(1<<u)|(1<<v);}
            }
            if parity!=0{continue;}
            count+=1;
            for v in 0..n{
                let ports:Vec<_>=es.iter().enumerate().filter(|(_,e)|e.0==v||e.1==v).map(|(i,_)|i).collect();
                let pattern=ports.iter().enumerate().fold(0usize,|acc,(j,&i)|acc|((((mask>>i)&1)as usize)<<j));
                patterns[v][pattern]+=1;
            }
        }
        for p in patterns{
            assert_eq!(p,[count/4,0,0,count/4,0,count/4,count/4,0]);
        }
    }
    for n in 1..=100u64{for h in 0..=n{
        if 20*h>=3*n{assert!(17*h>=3*(n-h));}
        if 4*h>=3*n{assert!(h>=3*(n-h));}
    }}
}
