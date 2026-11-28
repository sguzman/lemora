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
