//! Two exceptional parts of Petersen blow-ups, up to ordered-pair symmetry.
use super::{Graph,weighted};

fn petersen()->Graph{
    let v:Vec<u32>=(0..32u32).filter(|x|x.count_ones()==2).collect();
    let mut es=vec![];
    for i in 0..10{for j in i+1..10{if v[i]&v[j]==0{es.push((i,j));}}}
    Graph::new(10,&es).unwrap()
}
fn witness(a:u64,b:u64,c:u64,adjacent:bool)->(Vec<u64>,Vec<u64>){
    assert!(a<=1_000_000 && b<=1_000_000 && c<=1_000_000);
    let (b,c)=(b.max(c),b.min(c));
    let j=if adjacent{5}else{1};
    let mut w=vec![a;10];w[0]=b;w[j]=c;
    let mut x=vec![0;10];
    let k=(8*a+b+c)/2;
    if b+c>=2*a {
        let support=if adjacent{[1,2,3,4]}else{[2,3,4,7]};
        for i in support{x[i]=a;}
        x[0]=k-4*a;
    }else{
        let (support,trim)=if adjacent{([1,2,6,7,8],1)}else{([2,4,5,7,8],4)};
        for i in support{x[i]=a;}
        x[trim]-=5*a-k;
    }
    (w,x)
}
#[test]
fn both_pair_types_and_small_weights(){
    let g=petersen();
    assert!(!g.triangle());
    for adj in [false,true]{
        for a in 0..=5{for b in 0..=8{for c in 0..=8{
            let (w,x)=witness(a,b,c,adj);
            let n=8*a+b+c;
            assert_eq!(x.iter().sum::<u64>(),n/2);
            assert!(x.iter().zip(&w).all(|(x,w)|x<=w));
            let q=weighted::cost(&g,&x);
            assert!(50*q<=n*n);
            assert!(weighted::minimum(&g,&w).unwrap().edges<=q);
        }}}
    }
}
#[test]
fn extreme_weights(){
    let g=petersen();
    for adj in [false,true]{
        for (a,b,c) in [(0,0,0),(0,1_000_000,999_999),(1,0,1),(1_000_000,0,0),(1_000_000,999_999,1_000_000),(1,1_000_000,0)]{
            let (w,x)=witness(a,b,c,adj);
            let n=8*a+b+c;
            assert_eq!(x.iter().sum::<u64>(),n/2);
            assert!(x.iter().zip(&w).all(|(x,w)|x<=w));
            assert!(50*weighted::cost(&g,&x)<=n*n);
        }
    }
}
