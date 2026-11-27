//! Three exceptional parts: a uniform light-side construction.
use super::{Graph,weighted};
fn petersen()->Graph{
    let v:Vec<u32>=(0..32u32).filter(|x|x.count_ones()==2).collect();
    let mut es=vec![];
    for i in 0..10{for j in i+1..10{if v[i]&v[j]==0{es.push((i,j));}}}
    Graph::new(10,&es).unwrap()
}
// Return a five-vertex support and one endpoint of each disjoint edge.
fn support(g:&Graph,exceptions:u64)->Option<(u64,[usize;2])>{
    for mask in 0..1024u64{
        if mask&exceptions!=0||mask.count_ones()!=5||g.count(mask)!=2{continue;}
        let incident:Vec<_>=(0..10).filter(|&i|mask&(1<<i)!=0&&(g.adj[i]&mask).count_ones()==1).collect();
        if incident.len()!=4{continue;}
        let i=incident[0];
        let j=*incident.iter().find(|&&j|j!=i&&g.adj[i]&(1<<j)==0).unwrap();
        return Some((mask,[i,j]));
    }
    None
}
fn witness(a:u64,b:[u64;3],mask:u64,trim:[usize;2])->Vec<u64>{
    assert!(b.iter().sum::<u64>()<=3*a);
    let k=(7*a+b.iter().sum::<u64>())/2;
    let mut d=5*a-k;
    let mut x:Vec<_>=(0..10).map(|i|if mask&(1<<i)!=0{a}else{0}).collect();
    for i in trim {let z=d.min(a);x[i]-=z;d-=z;}
    assert_eq!(d,0);
    x
}
#[test]
fn all_120_exception_sets_have_matching_support(){
    let g=petersen();
    let mut count=0;
    for exceptions in (0..1024u64).filter(|x|x.count_ones()==3){
        let (mask,trim)=support(&g,exceptions).unwrap();
        assert_eq!(mask.count_ones(),5);
        assert_eq!(mask&exceptions,0);
        assert_eq!(g.adj[trim[0]]&(1<<trim[1]),0);
        count+=1;
        for a in 0..=3u64{
            for b in 0..=3*a{for c in 0..=3*a-b{for d in 0..=3*a-b-c{
                let bs=[b,c,d];
                let n=7*a+b+c+d;
                let x=witness(a,bs,mask,trim);
                let mut w=vec![a;10];
                for (i,v) in (0..10).filter(|&i|exceptions&(1<<i)!=0).zip(bs){w[i]=v;}
                assert_eq!(x.iter().sum::<u64>(),n/2);
                assert!(x.iter().zip(&w).all(|(x,w)|x<=w));
                assert_eq!(weighted::cost(&g,&x),2*a*a-a*(5*a-n/2));
                assert!(50*weighted::cost(&g,&x)<=n*n);
            }}}
        }
    }
    assert_eq!(count,120);
}
