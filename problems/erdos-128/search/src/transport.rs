#[cfg(test)]
use super::{Graph,weighted};

// Integer weights of the same total. Returns a witness and the amount of
// selected mass that had to be moved. No floating point.
#[cfg(test)]
fn transport(x:&[u64], old:&[u64], new:&[u64])->Option<(Vec<u64>,u64)>{
    if x.len()!=old.len() || old.len()!=new.len() ||
        old.iter().sum::<u64>()!=new.iter().sum::<u64>() ||
        x.iter().zip(old).any(|(a,b)|a>b) {return None;}
    let mut y:Vec<_>=x.iter().zip(new).map(|(&a,&b)|a.min(b)).collect();
    let moved=x.iter().sum::<u64>()-y.iter().sum::<u64>();
    let mut left=moved;
    for (a,&b) in y.iter_mut().zip(new){
        let add=left.min(b-*a); *a+=add; left-=add;
    }
    if left!=0 {return None;}
    Some((y,moved))
}

// Certify every weight vector within TV distance r of this reference.
// Inputs are bounded by weighted::minimum's constraints; u128 avoids
// overflow in the scaled integer comparison.
#[cfg(test)]
pub(crate) fn certifies(g:&Graph,w:&[u64],x:&[u64],r:u64)->bool{
    if g.triangle() || w.len()!=g.adj.len() || x.len()!=w.len() ||
        w.iter().any(|&v|v>1_000_000) || x.iter().zip(w).any(|(a,b)|a>b){return false;}
    let n=u128::from(w.iter().sum::<u64>());
    let k=n/2;
    let r=u128::from(r);
    if u128::from(x.iter().sum::<u64>())!=k || 3*r>2*k {return false;}
    let base=u128::from(weighted::cost(g,x));
    // Triangle-free bound 4 Q(new) <= 4 Q(old)+4kr-3r².
    50*(4*base+4*k*r-3*r*r)<=4*n*n
}

#[cfg(test)]
mod tests{
    use super::*;
    fn compositions(n:u64)->Vec<Vec<u64>>{
        let mut out=vec![];
        for a in 0..=n{for b in 0..=n-a{for c in 0..=n-a-b{
            out.push(vec![a,b,c,n-a-b-c]);
        }}}
        out
    }
    #[test]
    fn transport_and_bound_exhaustive_small(){
        let ps=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
        let ws=compositions(4);
        for mask in 0..64 {
            let es:Vec<_>=ps.iter().enumerate().filter(|(i,_)|mask&(1<<i)!=0).map(|(_,e)|*e).collect();
            let g=Graph::new(4,&es).unwrap();
            if g.triangle(){continue;}
            for old in &ws{
                let m=weighted::minimum(&g,old).unwrap();
                for new in &ws{
                    let (y,d)=transport(&m.selected,old,new).unwrap();
                    let tv: u64=old.iter().zip(new).map(|(&a,&b)|a.saturating_sub(b)).sum();
                    assert!(d<=tv);
                    assert_eq!(y.iter().sum::<u64>(),2);
                    assert!(y.iter().zip(new).all(|(a,b)|a<=b));
                    let q=weighted::cost(&g,&y);
                    assert!(4*q+3*d*d<=4*m.edges+8*d);
                    if certifies(&g,old,&m.selected,tv){
                        assert!(50*q<=16);
                    }
                }
            }
        }
    }
    #[test]
    fn clebsch_uniform_neighborhood(){
        let vs:Vec<u32>=(0..32u32).filter(|v|v.count_ones()%2==0).collect();
        let mut es=vec![];
        for i in 0..vs.len(){for j in i+1..vs.len(){
            if (vs[i]^vs[j]).count_ones()==4 {es.push((i,j));}
        }}
        let g=Graph::new(16,&es).unwrap();
        assert!(!g.triangle());
        let w=[100;16];
        let m=weighted::minimum(&g,&w).unwrap();
        assert_eq!(m.edges,40_000);
        assert!(certifies(&g,&w,&m.selected,14));
        assert!(!certifies(&g,&w,&m.selected,15));
        assert!(!certifies(&g,&w,&m.selected,u64::MAX));
    }
}
