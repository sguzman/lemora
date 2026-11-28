use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error { InvalidInput, Budget, Infeasible, Overflow }

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Instance {
    pub m: usize,
    pub demands: Vec<(usize, usize)>,
}

pub fn valuation(mut a: usize, p: usize) -> usize {
    assert!(a > 0 && p > 1);
    let mut e = 0;
    while a % p == 0 { a /= p; e += 1; }
    e
}

impl Instance {
    pub fn new(a: &[usize]) -> Result<Self, Error> {
        let m = *a.iter().max().ok_or(Error::InvalidInput)?;
        if a.iter().any(|&x| x < 2) || a.iter().collect::<BTreeSet<_>>().len() != a.len() {
            return Err(Error::InvalidInput);
        }
        let mut demands = BTreeMap::<usize, usize>::new();
        for &x in a {
            let mut y = x;
            let mut p = 2;
            while p <= y / p {
                while y % p == 0 {
                    let v = demands.entry(p).or_default();
                    *v = v.checked_add(1).ok_or(Error::Overflow)?;
                    y /= p;
                }
                p += 1;
            }
            if y > 1 {
                let v = demands.entry(y).or_default();
                *v = v.checked_add(1).ok_or(Error::Overflow)?;
            }
        }
        Ok(Self { m, demands: demands.into_iter().collect() })
    }

    pub fn direct_columns(&self, start: usize) -> Result<Vec<Vec<usize>>, Error> {
        (1..=self.m).map(|j| {
            let x = start.checked_add(j).ok_or(Error::Overflow)?;
            Ok(self.demands.iter().map(|&(p,_)| valuation(x,p)).collect())
        }).collect()
    }
}

/// Assumes p is prime, 2 <= p <= m. Budget is on allocated profile entries.
pub fn minimal_patterns(m: usize, p: usize, entry_budget: usize)
    -> Result<Vec<Vec<usize>>, Error>
{
    if p < 2 || p > m || (2..).take_while(|&d| d <= p/d).any(|d|p%d==0) {
        return Err(Error::InvalidInput);
    }
    let (mut q, mut e) = (p,1);
    while q <= m/p { q *= p; e += 1; }
    let many = (p-1).checked_mul(q).map_or(0, |v|m.saturating_sub(v));
    let count = (p-1).checked_mul(many).and_then(|x|q.checked_add(x)).ok_or(Error::Overflow)?;
    if count.checked_mul(m).ok_or(Error::Overflow)? > entry_budget {return Err(Error::Budget);}
    let mut out = Vec::with_capacity(count);
    for r in 0..q {
        let v: Vec<usize> = (1..=m).map(|j| {
            // r+j is not needed, so avoid overflow even for large m.
            let a = j % q;
            let residue = if r >= q-a {r-(q-a)} else {r+a};
            if residue == 0 {e} else {valuation(residue,p)}
        }).collect();
        let top: Vec<_> = v.iter().enumerate().filter_map(|(j,&x)|(x==e).then_some(j)).collect();
        if top.len() < p {out.push(v);}
        else {
            for j in top {
                let mut w=v.clone();
                w[j]+=1;
                out.push(w);
            }
        }
    }
    debug_assert_eq!(out.len(),count);
    Ok(out)
}

fn validate(cols: &[Vec<usize>], d: &[usize]) -> Result<(), Error> {
    if cols.iter().any(|x|x.len()!=d.len()) {Err(Error::InvalidInput)} else {Ok(())}
}

/// Dynamic programming on saturated demand vectors, 0/1 selection.
/// Work budget counts attempted state transitions, not only surviving states.
pub fn min_cover(cols: &[Vec<usize>], d: &[usize], work: &mut usize)
    -> Result<usize, Error>
{
    validate(cols,d)?;
    let mut states = BTreeMap::from([(vec![0usize;d.len()],0usize)]);
    if d.iter().all(|&x|x==0) {return Ok(0);}
    for col in cols {
        let mut next = states.clone();
        for (v,&cost) in &states {
            *work=work.checked_sub(1).ok_or(Error::Budget)?;
            let w:Vec<_>=v.iter().zip(col).zip(d).map(|((&a,&b),&c)|a.saturating_add(b).min(c)).collect();
            let k=cost.checked_add(1).ok_or(Error::Overflow)?;
            next.entry(w).and_modify(|old|*old=(*old).min(k)).or_insert(k);
        }
        states=next;
    }
    states.get(d).copied().ok_or(Error::Infeasible)
}

/// Independent subset enumeration for small diagnostic cases.
pub fn subset_oracle(cols: &[Vec<usize>], d: &[usize]) -> Result<usize, Error> {
    validate(cols,d)?;
    if cols.len()>20 {return Err(Error::Budget);}
    let mut best=None;
    for mask in 0usize..(1usize<<cols.len()) {
        let k=mask.count_ones() as usize;
        if best.is_some_and(|b|k>=b){continue;}
        let mut v=vec![0usize;d.len()];
        for (j,col) in cols.iter().enumerate(){
            if mask>>j&1!=0{
                for i in 0..d.len(){v[i]=v[i].saturating_add(col[i]).min(d[i]);}
            }
        }
        if v==d{best=Some(k);}
    }
    best.ok_or(Error::Infeasible)
}

#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Worst {pub minimum:usize, pub combinations:usize, pub profiles:Vec<Vec<usize>>}

/// Return exact worst minimum only after completing all combinations.
/// Separate budgets on materialized pattern entries, combinations and DP transitions.
pub fn worst_case(a:&Instance, entries:usize, combinations:usize, mut work:usize)
    -> Result<Worst,Error>
{
    let mut remain=entries;
    let mut count=1usize;
    let mut patterns=Vec::new();
    for &(p,_) in &a.demands {
        let local=minimal_patterns(a.m,p,remain)?;
        remain=remain.checked_sub(local.len().checked_mul(a.m).ok_or(Error::Overflow)?).ok_or(Error::Budget)?;
        count=count.checked_mul(local.len()).ok_or(Error::Overflow)?;
        if count>combinations {return Err(Error::Budget);}
        patterns.push(local);
    }
    if count>combinations{return Err(Error::Budget);}
    let d:Vec<_>=a.demands.iter().map(|&(_,d)|d).collect();
    let mut worst=Worst{minimum:0,combinations:count,profiles:vec![]};
    let mut indexes=vec![0;patterns.len()];
    for _ in 0..count {
        let cols:Vec<Vec<usize>>=(0..a.m).map(|j|patterns.iter().zip(&indexes).map(|(p,&i)|p[i][j]).collect()).collect();
        let v=min_cover(&cols,&d,&mut work)?;
        if worst.profiles.is_empty() || v>worst.minimum {
            worst.minimum=v;
            worst.profiles=patterns.iter().zip(&indexes).map(|(p,&i)|p[i].clone()).collect();
        }
        for (i,x) in indexes.iter_mut().enumerate(){
            *x+=1;
            if *x<patterns[i].len(){break;}
            *x=0;
        }
    }
    Ok(worst)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn local_patterns_exhaustive(){
        let mut total=0;let mut generated=0;
        for m in 2..=30{
            for p in [2,3,5,7,11,13,17,19,23,29].into_iter().filter(|&p|p<=m){
                let mut q=p;let mut e=1;
                while q<=m/p{q*=p;e+=1;}
                let ps=minimal_patterns(m,p,100000).unwrap();
                let actual:Vec<Vec<usize>>=(0..q*p).map(|r|(1..=m).map(|j|valuation(r+j,p).min(e+1)).collect()).collect();
                let exact:BTreeSet<Vec<usize>>=(0..q*p*p).map(|r|(1..=m).map(|j|valuation(r+j,p)).collect()).collect();
                assert_eq!(ps.len(),ps.iter().collect::<BTreeSet<_>>().len());
                assert_eq!(ps.len(),q+(p-1)*m.saturating_sub((p-1)*q));
                assert!(ps.iter().all(|v|exact.contains(v)));
                for v in &actual{
                    assert!(ps.iter().any(|w|w.iter().zip(v).all(|(x,y)|x<=y)));
                    total+=1;
                }
                generated+=ps.len();
            }
        }
        assert_eq!((total,generated),(23692,2450));
    }
    #[test]
    fn selected_combined_controls(){
        for (a,k) in [([2,3,6],18),([4,6,8],56),([2,4,8],8),([3,4,6],18)]{
            let a=Instance::new(&a).unwrap();
            let r=worst_case(&a,100000,100000,1000000).unwrap();
            assert_eq!((r.minimum,r.combinations),(3,k));
        }
    }
    #[test]
    fn compare_direct_shifts_and_subset_oracle(){
        // A small full realization period: p²q for p=2,3 at M=6.
        let a=Instance::new(&[2,3,6]).unwrap();
        let d:Vec<_>=a.demands.iter().map(|&(_,d)|d).collect();
        let mut best=0;
        for l in 0..16*27{
            let cols=a.direct_columns(l).unwrap();
            let k=subset_oracle(&cols,&d).unwrap();
            assert_eq!(min_cover(&cols,&d,&mut 100000).unwrap(),k);
            best=best.max(k);
        }
        assert_eq!(worst_case(&a,10000,10000,100000).unwrap().minimum,best);
    }
    #[test]
    fn explicit_budget_and_invalid(){
        assert_eq!(Instance::new(&[2,2]),Err(Error::InvalidInput));
        assert_eq!(Instance::new(&[1,2]),Err(Error::InvalidInput));
        assert_eq!(minimal_patterns(8,4,100),Err(Error::InvalidInput));
        assert_eq!(minimal_patterns(8,2,1),Err(Error::Budget));
        let a=Instance::new(&[2,3,6]).unwrap();
        assert_eq!(worst_case(&a,1000,1,1000),Err(Error::Budget));
        assert_eq!(worst_case(&a,1000,1000,0),Err(Error::Budget));
        assert_eq!(a.direct_columns(usize::MAX),Err(Error::Overflow));
        assert_eq!(min_cover(&[vec![1]],&[2],&mut 100),Err(Error::Infeasible));
    }
    #[test]
    fn factorial_dominance_and_dp(){
        for mask in 1usize..1<<7 {
            let a:Vec<_>=(2..=8).filter(|&x|mask>>(x-2)&1!=0).collect();
            let a=Instance::new(&a).unwrap();
            let d:Vec<_>=a.demands.iter().map(|&(_,d)|d).collect();
            for l in 0..=16{
                let cols=a.direct_columns(l).unwrap();
                let k=subset_oracle(&cols,&d).unwrap();
                assert_eq!(min_cover(&cols,&d,&mut 100000).unwrap(),k);
            }
        }
    }
}

/// Sufficient count-only condition: bins sorted by decreasing modulus, with
/// at most reserved already-chosen positions. No claim of necessity.
pub fn ordered_bin_bound(m: usize, reserved: usize, bins: &[usize]) -> Result<bool,Error> {
    if m==0 || reserved>m || bins.iter().any(|&b|b<2||b>m) {return Err(Error::InvalidInput);}
    let mut b=bins.to_vec();b.sort_unstable_by(|a,b|b.cmp(a));
    for (i,f) in b.into_iter().enumerate(){
        let need=reserved.checked_add(i).and_then(|x|x.checked_add(1)).ok_or(Error::Overflow)?;
        if m/f<need{return Ok(false);}
    }
    Ok(true)
}

#[cfg(test)]
mod assembly_tests{
    use super::*;
    #[test]
    fn adaptive_assembly_strict_example(){
        let a=[6,10,12,14,15,18,20,21,30,42,60];
        let bins=[[2,3],[2,5],[4,3],[2,7],[3,5],[2,9],[4,5],[3,7],[6,5],[6,7],[12,5]];
        for (&a,b) in a.iter().zip(bins){assert_eq!(a,b[0]*b[1]);}
        let instance=Instance::new(&a).unwrap();
        let atoms=a.iter().map(|&a|instance.demands.iter().filter(|&&(p,_)|a%p==0).count()).sum::<usize>();
        assert_eq!(atoms,25);
        assert!(instance.m/(2*a.len())<4); // any two nontrivial atoms exceed uniform threshold
        let mut flat=bins.into_iter().flatten().collect::<Vec<_>>();
        assert_eq!(flat.len(),2*a.len());
        assert!(ordered_bin_bound(instance.m,0,&flat).unwrap());
        assert!(!ordered_bin_bound(instance.m,1,&flat).unwrap());
        flat.sort_unstable_by(|a,b|b.cmp(a));
        for l in 0..=500{
            let mut selected=BTreeSet::new();
            for &f in &flat{
                let j=(1..=instance.m).find(|&j|(l+j)%f==0&&!selected.contains(&j)).unwrap();
                assert!(selected.insert(j));
            }
            assert_eq!(selected.len(),22);
            for &(p,d) in &instance.demands {
                assert!(selected.iter().map(|&j|valuation(l+j,p)).sum::<usize>()>=d);
            }
        }
    }
    #[test]
    fn common_divisor_control(){
        // Quotient interval contains floor(M/d) consecutive integers;
        // exact cover padded to n yields an original cover.
        let a=[6,10,14,18];let d=2;
        let orig=Instance::new(&a).unwrap();
        let reduced=Instance::new(&[3,5,7,9]).unwrap();
        let demand:Vec<_>=reduced.demands.iter().map(|&(_,v)|v).collect();
        let orig_d:Vec<_>=orig.demands.iter().map(|&(_,v)|v).collect();
        for l in 0..50{
            let m=orig.m/d;
            let qcols=reduced.direct_columns(l/d).unwrap();
            assert_eq!(qcols.len(),m);
            let k=min_cover(&qcols,&demand,&mut 100000).unwrap().max(a.len());
            let c=orig.direct_columns(l).unwrap();
            assert!(min_cover(&c,&orig_d,&mut 100000).unwrap()<=k);
        }
    }
}

fn gcd(mut a:usize,mut b:usize)->usize {
    while b!=0 {let r=a%b;a=b;b=r;} a
}

/// Reverse degree peeling of the prime-support conflict graph.
/// None means this sufficient ordering criterion fails, not that a cover fails.
/// Returned order works for every shift. O(s^2) time and O(s) auxiliary memory.
pub fn conflict_order(m:usize,bins:&[usize])->Result<Option<Vec<usize>>,Error>{
    if m==0 || bins.iter().any(|&f|f<2||f>m){return Err(Error::InvalidInput);}
    let s=bins.len();
    let mut degree=vec![0usize;s];
    for i in 0..s{for j in 0..i{if gcd(bins[i],bins[j])>1{
        degree[i]+=1;degree[j]+=1;
    }}}
    let mut live=vec![true;s];let mut order=Vec::with_capacity(s);
    for _ in 0..s{
        let Some(i)=(0..s).find(|&i|live[i]&&degree[i]<m/bins[i]) else{return Ok(None)};
        live[i]=false;order.push(i);
        for j in 0..s{if live[j]&&gcd(bins[i],bins[j])>1{degree[j]-=1;}}
    }
    order.reverse();Ok(Some(order))
}

/// Assign bins in a certified conflict order; coprime bins may share positions.
pub fn conflict_assign(m:usize,start:usize,bins:&[usize],order:&[usize])
    ->Result<Vec<usize>,Error>{
    if m==0||bins.iter().any(|&f|f<2||f>m)||order.len()!=bins.len()||
        order.iter().any(|&i|i>=bins.len())||
        order.iter().collect::<BTreeSet<_>>().len()!=bins.len(){return Err(Error::InvalidInput);}
    start.checked_add(m).ok_or(Error::Overflow)?;
    let mut positions=vec![0;bins.len()];
    for (k,&i) in order.iter().enumerate(){
        let j=(1..=m).find(|&j|(start+j)%bins[i]==0&&
            order[..k].iter().all(|&l|positions[l]!=j||gcd(bins[i],bins[l])==1))
            .ok_or(Error::Infeasible)?;
        positions[i]=j;
    }
    Ok(positions)
}

#[cfg(test)]
mod conflict_tests{
    use super::*;
    #[test]
    fn conflict_certificate_strict_example(){
        let a=[6,10,12,14,15,18,20,21,30,42,55,60];
        let pairs=[[2,3],[2,5],[4,3],[2,7],[3,5],[2,9],[4,5],[3,7],[6,5],[6,7],[5,11],[12,5]];
        for (&x,b) in a.iter().zip(pairs){assert_eq!(x,b[0]*b[1]);}
        let bins:Vec<_>=pairs.into_iter().flatten().collect();
        let inst=Instance::new(&a).unwrap();
        assert!(!ordered_bin_bound(60,0,&bins).unwrap());
        let order=conflict_order(60,&bins).unwrap().unwrap();
        for l in 0..=500{
            let positions=conflict_assign(60,l,&bins,&order).unwrap();
            for i in 0..bins.len(){for j in 0..i{
                if positions[i]==positions[j]{assert_eq!(gcd(bins[i],bins[j]),1);}
            }}
            let selected=positions.into_iter().collect::<BTreeSet<_>>();
            assert!(selected.len()<=2*a.len());
            for &(p,d) in &inst.demands{
                assert!(selected.iter().map(|&j|valuation(l+j,p)).sum::<usize>()>=d);
            }
        }
    }
    #[test]
    fn obstruction_and_validation(){
        assert_eq!(conflict_order(10,&[6,6]).unwrap(),None);
        assert!(conflict_order(10,&[6,7]).unwrap().is_some());
        assert_eq!(conflict_order(10,&[11]),Err(Error::InvalidInput));
        assert_eq!(conflict_assign(10,0,&[6,7],&[0,0]),Err(Error::InvalidInput));
        assert_eq!(conflict_assign(10,usize::MAX,&[6],&[0]),Err(Error::Overflow));
    }
    #[test]
    fn reverse_peeling_matches_exhaustive_orders(){
        fn exists(m:usize,b:&[usize],used:&mut Vec<usize>)->bool{
            if used.len()==b.len(){return true;}
            for i in 0..b.len(){
                if !used.contains(&i)&&used.iter().filter(|&&j|gcd(b[i],b[j])>1).count()<m/b[i]{
                    used.push(i);if exists(m,b,used){return true;}used.pop();
                }
            }
            false
        }
        for m in 2..=9{
            for i in 2..=m{for j in 2..=m{for k in 2..=m{for l in 2..=m{
                let b=[i,j,k,l];
                assert_eq!(conflict_order(m,&b).unwrap().is_some(),exists(m,&b,&mut vec![]));
            }}}}
        }
    }
}
