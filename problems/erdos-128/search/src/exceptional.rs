//! A direct half-set witness for a one-exceptional-part Petersen blow-up.
use super::{Graph,weighted};

fn petersen()->Graph{
    let v:Vec<u32>=(0..32u32).filter(|x|x.count_ones()==2).collect();
    let mut es=vec![];
    for i in 0..10{for j in i+1..10{if v[i]&v[j]==0{es.push((i,j));}}}
    Graph::new(10,&es).unwrap()
}
fn witness(a:u64,b:u64)->Vec<u64>{
    // Bounds match the weighted oracle's public budget.
    assert!(a<=1_000_000 && b<=1_000_000);
    let k=(9*a+b)/2;
    let mut x=vec![0;10];
    if b>=a{
        // Vertex 0 is isolated in the subgraph on 0,1,2,3,4.
        x[0]=k-4*a;
        x[1..5].fill(a);
    }else{
        // 1,2,3,4,5 induce exactly the edges 1-4 and 2-3.
        // Reduce part 1 by ceil((a-b)/2).
        x[1..6].fill(a);
        x[1]-=5*a-k;
    }
    x
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn all_small_ratios_and_exact_oracle(){
        let g=petersen();
        assert!(!g.triangle());
        for a in 0..=10u64{for b in 0..=100u64{
            let mut w=vec![a;10];w[0]=b;
            let x=witness(a,b);
            assert_eq!(x.iter().sum::<u64>(),(9*a+b)/2);
            assert!(x.iter().zip(&w).all(|(x,w)|x<=w));
            let q=weighted::cost(&g,&x);
            assert!(50*q<=(9*a+b).pow(2));
            assert!(weighted::minimum(&g,&w).unwrap().edges<=q);
        }}
    }
    #[test]
    fn boundary_and_large_weights(){
        let g=petersen();
        for (a,b) in [(0,1),(1,0),(1,1),(1,1_000_000),(1_000_000,0),(1_000_000,999_999),(1_000_000,1_000_000)]{
            let mut w=vec![a;10];w[0]=b;
            let x=witness(a,b);
            assert_eq!(x.iter().sum::<u64>(),(9*a+b)/2);
            assert!(x.iter().zip(&w).all(|(x,w)|x<=w));
            assert!(50*weighted::cost(&g,&x)<=(9*a+b).pow(2));
        }
    }
}
