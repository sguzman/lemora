//! Exact sufficient certificate for a continuous convex hull of weights.
use super::{Graph,weighted};

#[derive(Debug,PartialEq,Eq)]
enum Verdict { Certified, Invalid, Inconclusive }

fn mixed(g:&Graph,a:&[u64],b:&[u64])->u128 {
    let mut q=0;
    for i in 0..a.len(){for j in 0..i{
        if g.adj[i]&(1<<j)!=0{
            q+=u128::from(a[i])*u128::from(b[j])+u128::from(a[j])*u128::from(b[i]);
        }
    }}
    q
}

// Each pair is (weight vector, sparse-half witness). A common even
// total is required so the interpolated real half is exactly N/2.
fn certify(g:&Graph,points:&[(Vec<u64>,Vec<u64>)])->Verdict{
    if points.is_empty()||points.len()>64||g.triangle(){return Verdict::Invalid;}
    if points.iter().any(|(w,x)|w.len()!=g.adj.len()||x.len()!=w.len()||
        w.iter().any(|&v|v>1_000_000)||x.iter().zip(w).any(|(a,b)|a>b)){
        return Verdict::Invalid;
    }
    let n=points[0].0.iter().sum::<u64>();
    if n==0||n%2!=0||points.iter().any(|(w,x)|w.iter().sum::<u64>()!=n||
        x.iter().sum::<u64>()!=n/2){return Verdict::Invalid;}
    let threshold=u128::from(n).pow(2);
    for (i,(_,x)) in points.iter().enumerate(){
        if 50*u128::from(weighted::cost(g,x))>threshold{return Verdict::Inconclusive;}
        for (_,y) in &points[..i]{
            if 50*mixed(g,x,y)>2*threshold{return Verdict::Inconclusive;}
        }
    }
    Verdict::Certified
}

#[cfg(test)]
mod tests{
    use super::*;
    fn c5()->Graph{Graph::new(5,&[(0,1),(1,2),(2,3),(3,4),(0,4)]).unwrap()}
    #[test]
    fn region_touching_equality(){
        let g=c5();
        let points=vec![
            (vec![2,2,2,2,2],vec![2,0,2,1,0]),
            (vec![3,1,2,2,2],vec![3,0,2,0,0]),
            (vec![2,1,3,2,2],vec![2,0,3,0,0]),
        ];
        assert_eq!(weighted::cost(&g,&points[0].1),2);
        assert_eq!(certify(&g,&points),Verdict::Certified);
        // Sample rational convex combinations with denominator 10.
        // Multiplying by ten gives integer weights of total 100.
        for a in 0..=10u64{for b in 0..=10-a{
            let cs=[a,b,10-a-b];
            let w:Vec<u64>=(0..5).map(|i|(0..3).map(|j|cs[j]*points[j].0[i]).sum()).collect();
            let x:Vec<u64>=(0..5).map(|i|(0..3).map(|j|cs[j]*points[j].1[i]).sum()).collect();
            assert_eq!(x.iter().sum::<u64>(),50);
            assert!(x.iter().zip(&w).all(|(a,b)|a<=b));
            assert!(50*weighted::cost(&g,&x)<=10000);
        }}
    }
    #[test]
    fn endpoints_alone_do_not_certify(){
        let g=Graph::new(2,&[(0,1)]).unwrap();
        let points=vec![(vec![2,0],vec![1,0]),(vec![0,2],vec![0,1])];
        assert_eq!(certify(&g,&points),Verdict::Inconclusive);
    }
    #[test]
    fn invalid_inputs(){
        let g=c5();
        assert_eq!(certify(&g,&[]),Verdict::Invalid);
        assert_eq!(certify(&g,&[(vec![1;5],vec![1,1,0,0,0])]),Verdict::Invalid);
        assert_eq!(certify(&g,&[(vec![2;5],vec![3,0,2,0,0])]),Verdict::Invalid);
    }
}
