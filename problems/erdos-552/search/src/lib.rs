//! Prime-order orthogonality graphs; finite diagnostic controls only.
#[derive(Debug,Clone,PartialEq,Eq)]
pub enum Error { InvalidPrime, Budget, InvalidSubset }
#[derive(Debug,Clone)]
pub struct Polarity { pub q:usize, pub rows:Vec<Vec<bool>> }
impl Polarity {
    pub fn new(q:usize, budget:usize)->Result<Self,Error>{
        if q<2||(2..).take_while(|&d|d<=q/d).any(|d|q%d==0){return Err(Error::InvalidPrime);}
        let v=q.checked_mul(q).and_then(|x|x.checked_add(q)).and_then(|x|x.checked_add(1)).ok_or(Error::Budget)?;
        if v.checked_mul(v).ok_or(Error::Budget)?>budget{return Err(Error::Budget);}
        let mut points=Vec::with_capacity(v);
        for a in 0..q{for b in 0..q{points.push([1,a,b]);}}
        for a in 0..q{points.push([0,1,a]);}points.push([0,0,1]);
        let rows=points.iter().map(|x|points.iter().map(|y|
            (0..3).map(|k|(x[k] as u128)*(y[k] as u128)).sum::<u128>()%(q as u128)==0
        ).collect()).collect();
        Ok(Self{q,rows})
    }
    /// Counts ordered internal incidences including one per loop, and simple minimum degree.
    pub fn induced(&self,keep:&[bool])->Result<(usize,usize),Error>{
        if keep.len()!=self.rows.len()||!keep.iter().any(|&x|x){return Err(Error::InvalidSubset);}
        let mut total=0;let mut min=usize::MAX;
        for (i,row) in self.rows.iter().enumerate(){if keep[i]{
            let k=row.iter().zip(keep).filter(|(a,b)|**a&&**b).count();
            total+=k;min=min.min(k-usize::from(row[i]));
        }}
        Ok((total,min))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_polarity_identity(){
        for q in [2,3,5,7,11]{
            let g=Polarity::new(q,100000).unwrap();let v=g.rows.len();
            assert_eq!(v,q*q+q+1);
            for i in 0..v{
                assert_eq!(g.rows[i].iter().filter(|&&x|x).count(),q+1);
                for j in 0..v{
                    assert_eq!(g.rows[i][j],g.rows[j][i]);
                    assert_eq!(g.rows[i].iter().zip(&g.rows[j]).filter(|(a,b)|**a&&**b).count(),if i==j{q+1}else{1});
                }
            }
        }
        assert!(matches!(Polarity::new(4,100000),Err(Error::InvalidPrime)));
        assert!(matches!(Polarity::new(11,1),Err(Error::Budget)));
    }
    #[test]
    fn exact_induced_spectral_inequality(){
        let mut checked=0;
        for q in [2,3]{
            let g=Polarity::new(q,100000).unwrap();let v=g.rows.len();
            for mask in 1usize..1<<v{
                let keep:Vec<_>=(0..v).map(|i|mask>>i&1!=0).collect();
                let m=mask.count_ones() as i128;
                let (b,d)=g.induced(&keep).unwrap();
                let v=v as i128;let q=q as i128;
                let error=v*b as i128-(q+1)*m*m;
                assert!(error*error<=q*m*m*(v-m)*(v-m));
                assert!(d as i128*m<=b as i128);
                checked+=1;
            }
        }
        assert_eq!(checked,8318);
    }
}

/// Exact codegree certificate for a simple C4-free graph.
/// None means malformed adjacency or a pair with two common neighbors.
pub fn codegree_certificate(a:&[Vec<bool>])->Option<(Vec<usize>,Vec<usize>,u128)>{
    let m=a.len();
    if m==0||a.iter().any(|r|r.len()!=m){return None;}
    let d:Vec<_>=a.iter().map(|r|r.iter().filter(|&&x|x).count()).collect();
    let delta=*d.iter().min()?;
    let mut missing=vec![0usize;m];
    for i in 0..m{
        if a[i][i]{return None;}
        for j in i+1..m{
            if a[i][j]!=a[j][i]{return None;}
            match a[i].iter().zip(&a[j]).filter(|(x,y)|**x&&**y).count(){
                0=>{missing[i]+=1;missing[j]+=1;},
                1=>{},
                _=>return None,
            }
        }
    }
    let norm=d.iter().map(|&x|((x-delta) as u128).pow(2)).sum::<u128>()
        +missing.iter().map(|&x|x as u128).sum::<u128>();
    Some((d,missing,norm))
}
#[cfg(test)]
mod deficiency_tests {
    use super::*;
    #[test]
    fn all_simple_graphs_on_five_vertices(){
        let m=5usize;let mut accepted=0;
        for mask in 0..1usize<<10{
            let mut a=vec![vec![false;m];m];let mut bit=0;
            for i in 0..m{for j in i+1..m{a[i][j]=mask>>bit&1!=0;a[j][i]=a[i][j];bit+=1;}}
            let cycle=(0..m).any(|i|(0..m).any(|j|(0..m).any(|k|(0..m).any(|l|
                i!=j&&i!=k&&i!=l&&j!=k&&j!=l&&k!=l&&a[i][j]&&a[j][k]&&a[k][l]&&a[l][i]))));
            let cert=codegree_certificate(&a);assert_eq!(cert.is_some(),!cycle);
            if let Some((d,b,norm))=cert{
                accepted+=1;
                let delta=*d.iter().min().unwrap();
                let mut direct=0u128;
                for i in 0..m{
                    let two_steps=(0..m).filter(|&j|a[i][j]).map(|j|d[j]-1).sum::<usize>();
                    assert_eq!(b[i],m-1-two_steps);
                    if delta>=1{assert!(d[i]*(delta-1)<=m-1);}
                    for j in 0..m{
                        let entry=a[i].iter().zip(&a[j]).filter(|(x,y)|**x&&**y).count() as i128
                            -1-if i==j{delta as i128-1}else{0};
                        direct+=(entry*entry) as u128;
                    }
                }
                assert_eq!(norm,direct);
            }
        }
        assert!(accepted>0&&accepted<1024);
    }
    #[test]
    fn polarity_missing_codegrees(){
        for q in [2,3,5,7]{
            let g=Polarity::new(q,100000).unwrap();
            let mut a=g.rows.clone();
            for (i,row) in a.iter_mut().enumerate(){row[i]=false;}
            let (d,b,_)=codegree_certificate(&a).unwrap();
            assert!(d.iter().all(|&x|x==q||x==q+1));
            assert!(b.iter().all(|&x|x<=q+1));
        }
    }
}

/// Cyclic sum graph: x != y adjacent iff x+y is in S modulo m.
/// Return difference multiplicities and the loopless adjacency matrix.
pub fn cyclic_sum_graph(m:usize,s:&[usize],budget:usize)
    ->Result<(Vec<usize>,Vec<Vec<bool>>),Error>{
    if m==0||s.iter().any(|&x|x>=m){return Err(Error::InvalidSubset);}
    if m.checked_mul(m).ok_or(Error::Budget)?>budget{return Err(Error::Budget);}
    let mut set=vec![false;m];
    for &x in s{if set[x]{return Err(Error::InvalidSubset);}set[x]=true;}
    let mut diff=vec![0;m];
    for &x in s{for &y in s{
        let h=if x>=y{x-y}else{m-(y-x)};
        diff[h]+=1;
    }}
    let a=(0..m).map(|x|(0..m).map(|y|{
        let z=if x>=m-y{x-(m-y)}else{x+y};
        x!=y&&set[z]
    }).collect()).collect();
    Ok((diff,a))
}
#[cfg(test)]
mod cyclic_tests {
    use super::*;
    #[test]
    fn sidon_and_loop_removal_controls(){
        let mut checks=0;
        let mut exceptions=0;
        for m in 1..=12usize{
            for mask in 0..1usize<<m{
                let s:Vec<_>=(0..m).filter(|&x|mask>>x&1!=0).collect();
                let (diff,a)=cyclic_sum_graph(m,&s,1000).unwrap();
                let sidon=diff[1..].iter().all(|&r|r<=1);
                let cert=codegree_certificate(&a);
                if sidon{assert!(cert.is_some());}
                if let Some((d,_,_))=cert{
                    assert!(d.iter().all(|&x|x==s.len()||x+1==s.len()));
                    if !sidon{
                        exceptions+=1;
                        assert!(m/(if m%2==0{2}else{1})<=2*s.len());
                    }
                }
                if m/(if m%2==0{2}else{1})>2*s.len(){
                    assert_eq!(sidon,codegree_certificate(&a).is_some());
                }
                for r in (1..=m).filter(|&r|m%r==0){
                    let mut c=vec![0usize;r];
                    for &x in &s{c[x%r]+=1;}
                    for h in 0..r{
                        let cross:usize=(0..r).map(|i|c[i]*c[(i+r-h)%r]).sum();
                        let projected:usize=(h..m).step_by(r).map(|j|diff[j]).sum();
                        assert_eq!(cross,projected);
                        if sidon{
                            assert!(cross<=m/r+if h==0{s.len()}else{1}-1);
                        }
                    }
                }
                checks+=1;
            }
        }
        assert_eq!(checks,8190);
        assert!(exceptions>0);
    }
}

/// Necessary order-two character filter for strict modular Sidon sets.
/// Returns false for a proven parity obstruction; true is not existence.
pub fn parity_feasible(m:usize,k:usize)->bool{
    if m==0||k>m{return false;}
    let Some(used)=k.checked_mul(k.saturating_sub(1)) else{return false;};
    let Some(e)=m.checked_sub(1).and_then(|n|n.checked_sub(used)) else{return false;};
    if m%2!=0{return true;}
    if e==0||e%2==0{return false;}
    let center=k as i128-1-if (m/2)%2==0{1}else{-1};
    (k%2..=k).step_by(2).any(|a|{
        let diff=(a as i128)*(a as i128)-center;
        diff.abs()<=(e-1) as i128&&(diff+(e-1) as i128).rem_euclid(4)==0
    })
}
#[cfg(test)]
mod parity_tests {
    use super::*;
    #[test]
    fn exact_character_and_missing_involution(){
        for m in (2..=12usize).step_by(2){for mask in 0..1usize<<m{
            let s:Vec<_>=(0..m).filter(|&x|mask>>x&1!=0).collect();
            let (r,_)=cyclic_sum_graph(m,&s,1000).unwrap();
            if r[1..].iter().any(|&x|x>1){continue;}
            let k=s.len() as i128;
            let a:i128=s.iter().map(|x|if x%2==0{1}else{-1}).sum();
            let chi:i128=(1..m).filter(|&x|r[x]==0)
                .map(|x|if x%2==0{1}else{-1}).sum();
            assert_eq!(a*a,k-1-chi);
            assert_eq!(r[m/2],0);
            assert!(parity_feasible(m,s.len()));
        }}
    }
    #[test]
    fn infinite_exact_size_obstruction_controls(){
        for j in 1..=100usize{
            let k=4*j*j+1;let m=k*(k-1)+2;
            assert!(!parity_feasible(m,k));
            assert!(parity_feasible(m,k-1));
        }
        assert!(parity_feasible(14,4));
        assert!(!parity_feasible(22,5));
    }
}

#[cfg(test)]
mod extension_tests {
    use super::*;
    fn simple(q:usize)->(Vec<Vec<bool>>,Vec<bool>){
        let g=Polarity::new(q,100000).unwrap();
        let abs:Vec<_>=(0..g.rows.len()).map(|i|g.rows[i][i]).collect();
        let mut a=g.rows;
        for (i,row) in a.iter_mut().enumerate(){row[i]=false;}
        (a,abs)
    }
    fn common(a:&[Vec<bool>],i:usize,j:usize)->usize{
        a[i].iter().zip(&a[j]).filter(|(x,y)|**x&&**y).count()
    }
    fn one_vertex_valid(a:&[Vec<bool>],s:&[usize])->bool{
        for (i,&x) in s.iter().enumerate(){for &y in &s[..i]{
            if common(a,x,y)>0{return false;}
        }}
        true
    }
    #[test]
    fn polarity_missing_pairs_bipartite_and_extensions(){
        for q in [2,3,5]{
            let (a,u)=simple(q);let n=a.len();
            for i in 0..n{for j in 0..i{
                assert_eq!(common(&a,i,j)==0,a[i][j]&&(u[i]!=u[j]));
                assert!(!(a[i][j]&&u[i]&&u[j]));
            }}
            if q<=3{
                for mask in 1usize..1<<n{
                    let s:Vec<_>=(0..n).filter(|&i|mask>>i&1!=0).collect();
                    if one_vertex_valid(&a,&s){assert!(s.len()<=2);}
                }
            }else{
                for i in 0..n{for j in 0..i{for k in 0..j{
                    assert!(!one_vertex_valid(&a,&[i,j,k]));
                }}}
            }
        }
    }
    #[test]
    fn edge_edit_budget_all_fano_subgraphs(){
        let (core,u)=simple(2);let n=core.len();
        let edges:Vec<_>=(0..n).flat_map(|i|(0..i).map(move |j|(i,j)))
            .filter(|&(i,j)|core[i][j]).collect();
        let mut checks=0;
        for deleted in 0usize..1<<edges.len(){
            let mut a=core.clone();
            for (k,&(i,j)) in edges.iter().enumerate(){if deleted>>k&1!=0{a[i][j]=false;a[j][i]=false;}}
            let lost=(0..n).flat_map(|i|(0..i).map(move |j|(i,j)))
                .filter(|&(i,j)|u[i]==u[j]&&common(&a,i,j)==0).count();
            let budget=4*deleted.count_ones() as usize;
            assert!(lost<=budget);
            for mask in 0usize..1<<n{
                let s:Vec<_>=(0..n).filter(|&i|mask>>i&1!=0).collect();
                let mut g=a.clone();
                for (i,row) in g.iter_mut().enumerate(){row.push(mask>>i&1!=0);}
                let mut row:Vec<_>=(0..n).map(|i|mask>>i&1!=0).collect();row.push(false);g.push(row);
                let valid=one_vertex_valid(&a,&s);
                assert_eq!(valid,codegree_certificate(&g).is_some());
                if valid{
                    let x=s.iter().filter(|&&i|u[i]).count();let y=s.len()-x;
                    let pairs=x*x.saturating_sub(1)/2+y*y.saturating_sub(1)/2;
                    assert!(pairs<=lost);
                    let c=s.len();
                    if c>=2{assert!(c*(c-2)<=4*budget);}
                }
                checks+=1;
            }
        }
        assert_eq!(checks,(1usize<<edges.len())*(1usize<<n));
        assert_eq!(checks,65536);
    }
}
