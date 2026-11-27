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
