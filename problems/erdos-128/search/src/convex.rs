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

/* For exactly two points, test the entire quadratic on the simplex.
   The older coefficient test remains sufficient for arbitrary hulls.
   Reuse validation by requiring valid endpoints before computing. */
fn certify_segment(g:&Graph,points:&[(Vec<u64>,Vec<u64>)])->Verdict{
    if points.len()!=2{return Verdict::Invalid;}
    match certify(g,points){
        Verdict::Certified=>return Verdict::Certified,
        Verdict::Invalid=>return Verdict::Invalid,
        Verdict::Inconclusive=>{}
    }
    let n=u128::from(points[0].0.iter().sum::<u64>());
    let t=n*n;
    // Scale by 50, so no floating point or divisibility assumption.
    let a=50*u128::from(weighted::cost(g,&points[0].1));
    let c=50*u128::from(weighted::cost(g,&points[1].1));
    if a>t||c>t{return Verdict::Inconclusive;}
    let b=50*mixed(g,&points[0].1,&points[1].1);
    if b<=2*t{return Verdict::Certified;}
    let (u,v,e)=(t-a,t-c,b-2*t);
    // Bounds of certify() guarantee these products fit u128:
    // N<=20*10^6, all scaled coefficients <=50*N^2.
    if e*e<=4*u*v{Verdict::Certified}else{Verdict::Inconclusive}
}

#[cfg(test)]
mod segment_tests{
    use super::*;
    #[test]
    fn petersen_segment_improves_coefficient_test(){
        let vs:Vec<u32>=(0..32u32).filter(|v|v.count_ones()==2).collect();
        let mut edges=vec![];
        for i in 0..vs.len(){for j in 0..i{if vs[i]&vs[j]==0{edges.push((j,i));}}}
        let g=Graph::new(10,&edges).unwrap();
        let p=vec![
            (vec![9,9,12,6,8,14,11,12,9,10],vec![9,0,0,0,8,0,11,12,0,10]),
            (vec![11,18,6,10,17,10,7,8,6,7],vec![11,0,0,0,17,0,7,8,0,7]),
        ];
        assert_eq!(weighted::cost(&g,&p[0].1),178);
        assert_eq!(weighted::cost(&g,&p[1].1),196);
        assert_eq!(mixed(&g,&p[0].1,&p[1].1),416);
        assert_eq!(certify(&g,&p),Verdict::Inconclusive);
        assert_eq!(certify_segment(&g,&p),Verdict::Certified);
        for k in 0..=100u64{
            let x:Vec<u64>=(0..10).map(|i|(100-k)*p[0].1[i]+k*p[1].1[i]).collect();
            assert!(50*weighted::cost(&g,&x)<=100_000_000);
        }
    }
    #[test]
    fn rejects_bad_interpolation_and_invalid(){
        let g=Graph::new(2,&[(0,1)]).unwrap();
        let p=vec![(vec![2,0],vec![1,0]),(vec![0,2],vec![0,1])];
        assert_eq!(certify_segment(&g,&p),Verdict::Inconclusive);
        assert_eq!(certify_segment(&g,&p[..1]),Verdict::Invalid);
    }
}

/* Scaled diagonal dominance of the deficit's negative part.
   A positive integer scaling is the certificate, not a numerical solver.
   Dropping nonnegative mixed coefficients only weakens the deficit. */
fn diagonal_budget(u:&[u128],e:&[Vec<u128>],d:&[u128])->bool{
    let m=u.len();
    if m==0 || m>64 || d.len()!=m || e.len()!=m ||
        d.iter().any(|&x| x==0 || x>1_000_000) ||
        e.iter().any(|row|row.len()!=m) ||
        u.iter().any(|&x|x>20_000_000_000_000_000) ||
        e.iter().flatten().any(|&x|x>20_000_000_000_000_000) {return false;}
    for i in 0..m {
        if e[i][i]!=0 || (0..m).any(|j|e[i][j]!=e[j][i]) {return false;}
        let spent:u128=(0..m).map(|j|e[i][j]*d[j]).sum();
        if spent>2*u[i]*d[i] {return false;}
    }
    true
}
fn certify_scaled(g:&Graph,points:&[(Vec<u64>,Vec<u64>)],d:&[u128])->Verdict{
    if d.len()!=points.len()||d.iter().any(|&x|x==0||x>1_000_000){return Verdict::Invalid;}
    match certify(g,points){
        Verdict::Certified=>return Verdict::Certified,
        Verdict::Invalid=>return Verdict::Invalid,
        Verdict::Inconclusive=>{}
    }
    let n=u128::from(points[0].0.iter().sum::<u64>());
    let t=n*n;
    let mut u=vec![];
    let mut e=vec![vec![0;points.len()];points.len()];
    for (i,(_,x)) in points.iter().enumerate(){
        let q=50*u128::from(weighted::cost(g,x));
        if q>t{return Verdict::Inconclusive;}
        u.push(t-q);
        for j in 0..i {
            e[i][j]=(50*mixed(g,x,&points[j].1)).saturating_sub(2*t);
            e[j][i]=e[i][j];
        }
    }
    if diagonal_budget(&u,&e,d){Verdict::Certified}else{Verdict::Inconclusive}
}

#[cfg(test)]
mod scaling_tests{
    use super::*;
    #[test]
    fn pairwise_is_not_global(){
        // u_i=1, all e_ij=2: every pair passes 2x2 copositivity,
        // but at (1,1,1) the deficit is 3-6=-3.
        let e=vec![vec![0,2,2],vec![2,0,2],vec![2,2,0]];
        for row in &e{assert!(row.iter().all(|&v|v*v<=4));}
        assert!(!diagonal_budget(&[1,1,1],&e,&[1,1,1]));
    }
    #[test]
    fn petersen_triangle_certificate(){
        let vs:Vec<u32>=(0..32u32).filter(|v|v.count_ones()==2).collect();
        let mut es=vec![];
        for i in 0..vs.len(){for j in 0..i{if vs[i]&vs[j]==0{es.push((j,i));}}}
        let g=Graph::new(10,&es).unwrap();
        let p=vec![
            (vec![9,9,12,6,8,14,11,12,9,10],vec![9,0,0,0,8,0,11,12,0,10]),
            (vec![11,18,6,10,17,10,7,8,6,7],vec![11,0,0,0,17,0,7,8,0,7]),
            (vec![10,9,12,6,8,14,10,12,9,10],vec![10,0,0,0,8,0,10,12,0,10]),
        ];
        assert_eq!(weighted::cost(&g,&p[2].1),180);
        assert_eq!(mixed(&g,&p[1].1,&p[2].1),406);
        assert!(mixed(&g,&p[0].1,&p[2].1)<=400);
        assert_eq!(certify(&g,&p),Verdict::Inconclusive);
        assert_eq!(certify_scaled(&g,&p,&[1,1,1]),Verdict::Inconclusive);
        assert_eq!(certify_scaled(&g,&p,&[3,8,2]),Verdict::Certified);
        assert_eq!(certify_scaled(&g,&p,&[3,0,2]),Verdict::Invalid);
        for a in 0..=20u64{for b in 0..=20-a{
            let cs=[a,b,20-a-b];
            let x:Vec<u64>=(0..10).map(|i|(0..3).map(|j|cs[j]*p[j].1[i]).sum()).collect();
            assert!(50*weighted::cost(&g,&x)<=4_000_000);
        }}
    }
    #[test]
    fn reject_asymmetric_or_overbudget(){
        assert!(!diagonal_budget(&[2,2],&[vec![0,1],vec![2,0]],&[1,1]));
        assert!(!diagonal_budget(&[2,2],&[vec![0,1],vec![1,0]],&[1,u128::MAX]));
    }
}
