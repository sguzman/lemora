//! Bounded integer weight-space coverage. Unresolved is never a counterexample.
use super::{Graph,weighted,transport};

#[derive(Debug, Default, PartialEq, Eq)]
struct Report { nodes:usize, certified:usize, infeasible:usize, unresolved:usize }

fn representative(lo:&[u64],hi:&[u64],n:u64)->Option<Vec<u64>>{
    if lo.len()!=hi.len() || lo.iter().zip(hi).any(|(a,b)|a>b) ||
        lo.iter().sum::<u64>()>n || hi.iter().sum::<u64>()<n {return None;}
    let mut w=lo.to_vec();
    let mut left=n-w.iter().sum::<u64>();
    for (a,&b) in w.iter_mut().zip(hi){
        let d=left.min(b-*a); *a+=d; left-=d;
    }
    (left==0).then_some(w)
}

fn cover(g:&Graph,lo:&[u64],hi:&[u64],n:u64,budget:usize)->Result<Report,&'static str>{
    if g.triangle() || lo.len()!=g.adj.len() || hi.len()!=lo.len() ||
        hi.iter().any(|&x|x>1_000_000) || lo.iter().zip(hi).any(|(a,b)|a>b) ||
        n>20_000_000 {return Err("outside region budget or triangle present");}
    let mut out=Report::default();
    let mut stack=vec![(lo.to_vec(),hi.to_vec())];
    while let Some((lo,hi))=stack.pop(){
        if out.nodes>=budget {
            out.unresolved+=stack.len()+1;
            break;
        }
        out.nodes+=1;
        let Some(w)=representative(&lo,&hi,n) else {out.infeasible+=1;continue;};
        let m=weighted::minimum(g,&w)?;
        // Any feasible point of this box loses at most this much of the
        // selected witness. Also bound by total possible weight movement.
        let r1:u64=m.selected.iter().zip(&lo).map(|(&x,&l)|x.saturating_sub(l)).sum();
        let r2:u64=w.iter().zip(&hi).map(|(&x,&h)|h-x).sum();
        let r=r1.min(r2);
        if transport::certifies(g,&w,&m.selected,r){
            out.certified+=1;
            continue;
        }
        let split=(0..lo.len()).max_by_key(|&i|hi[i]-lo[i]);
        match split {
            Some(i) if hi[i]>lo[i]=>{
                let mid=lo[i]+(hi[i]-lo[i])/2;
                let mut left_hi=hi.clone();left_hi[i]=mid;
                let mut right_lo=lo.clone();right_lo[i]=mid+1;
                stack.push((right_lo,hi));
                stack.push((lo,left_hi));
            }
            _=>out.unresolved+=1
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn pentagon_integer_simplex(){
        let g=Graph::new(5,&[(0,1),(1,2),(2,3),(3,4),(0,4)]).unwrap();
        let report=cover(&g,&[0;5],&[10;5],10,100_000).unwrap();
        println!("C5 total=10 {report:?}");
        assert_eq!(report.unresolved,0);
        assert!(report.certified>0);
        // Independent complete census of integer weight vectors.
        for a in 0..=10{for b in 0..=10-a{for c in 0..=10-a-b{for d in 0..=10-a-b-c{
            let w=[a,b,c,d,10-a-b-c-d];
            assert!(weighted::minimum(&g,&w).unwrap().edges<=2);
        }}}}
    }
    #[test]
    fn budget_is_not_a_proof(){
        let g=Graph::new(5,&[(0,1),(1,2),(2,3),(3,4),(0,4)]).unwrap();
        assert_eq!(cover(&g,&[0;5],&[10;5],10,0).unwrap().unresolved,1);
        assert!(cover(&g,&[0;5],&[10;5],10,1).unwrap().unresolved>0);
        assert!(cover(&g,&[11;5],&[10;5],10,100).is_err());
    }
    #[test]
    fn singleton_and_empty_region(){
        let g=Graph::new(5,&[(0,1),(1,2),(2,3),(3,4),(0,4)]).unwrap();
        assert_eq!(cover(&g,&[2;5],&[2;5],10,1).unwrap().certified,1);
        assert_eq!(cover(&g,&[3;5],&[3;5],10,1).unwrap().infeasible,1);
    }
}
