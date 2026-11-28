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

/// Exact weighted matching on fixed-prime-power types, at most 20 types.
/// A type is a prime p occurring to one fixed exponent whenever present.
/// The returned partition is sufficient for all interval shifts.
/// Exhausted budgets never return a partial optimum.
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct PairPartition {
    pub types:Vec<usize>, pub pairs:Vec<(usize,usize)>,
    pub bins:Vec<usize>, pub savings:usize, pub states:usize,
}
pub fn fixed_type_partition(a:&[usize],mut work:usize)->Result<PairPartition,Error>{
    let instance=Instance::new(a)?;
    let n=instance.demands.len();
    if n>20{return Err(Error::Budget);}
    let mut types=vec![0usize;n];
    let mut masks=Vec::with_capacity(a.len());
    let mut atoms=0usize;
    let mut weights=vec![vec![0usize;n];n];
    for &x in a{
        let mut mask=0u32;
        for (i,&(p,_)) in instance.demands.iter().enumerate(){
            if x%p!=0{continue;}
            let mut q=1;
            for _ in 0..valuation(x,p){q*=p;}
            if types[i]!=0&&types[i]!=q{return Err(Error::InvalidInput);}
            types[i]=q;
            mask|=1u32<<i;
            atoms=atoms.checked_add(1).ok_or(Error::Overflow)?;
        }
        for i in 0..n{if mask>>i&1!=0{
            for j in 0..i{if mask>>j&1!=0{
                weights[i][j]+=1;weights[j][i]+=1;
            }}
        }}
        masks.push(mask);
    }
    fn solve(mask:u32,w:&[Vec<usize>],memo:&mut BTreeMap<u32,(usize,Option<usize>)>,work:&mut usize)
        ->Result<usize,Error>{
        if mask==0{return Ok(0);}
        if let Some(&(v,_))=memo.get(&mask){return Ok(v);}
        *work=work.checked_sub(1).ok_or(Error::Budget)?;
        let i=mask.trailing_zeros() as usize;let rest=mask&!(1u32<<i);
        let mut best=(solve(rest,w,memo,work)?,None);
        let mut rem=rest;
        while rem!=0{
            let j=rem.trailing_zeros() as usize;rem&=rem-1;
            if w[i][j]==0{continue;}
            let v=solve(rest&!(1u32<<j),w,memo,work)?.checked_add(w[i][j]).ok_or(Error::Overflow)?;
            if v>best.0{best=(v,Some(j));}
        }
        memo.insert(mask,best);Ok(best.0)
    }
    let all=(1u32<<n)-1;
    let mut memo=BTreeMap::new();
    let savings=solve(all,&weights,&mut memo,&mut work)?;
    let mut mask=all;let mut pairs=vec![];
    while mask!=0{
        let i=mask.trailing_zeros() as usize;
        let (_,partner)=memo[&mask];mask&=!(1u32<<i);
        if let Some(j)=partner{pairs.push((i,j));mask&=!(1u32<<j);}
    }
    let mut bins=Vec::with_capacity(atoms-savings);
    for mut mask in masks{
        for &(i,j) in &pairs{
            let pair=(1u32<<i)|(1u32<<j);
            if mask&pair==pair{
                bins.push(types[i].checked_mul(types[j]).ok_or(Error::Overflow)?);
                mask&=!pair;
            }
        }
        while mask!=0{let i=mask.trailing_zeros() as usize;mask&=mask-1;bins.push(types[i]);}
    }
    debug_assert_eq!(bins.len(),atoms-savings);
    Ok(PairPartition{types,pairs,bins,savings,states:memo.len()})
}

#[cfg(test)]
mod fixed_type_tests{
    use super::*;
    #[test]
    fn all_four_type_subsets(){
        // Fixed powers 4,9,5,7, not merely squarefree.
        let types=[4,9,5,7];
        let universe:Vec<_>=(1usize..16).map(|mask|(0..4).filter(|&i|mask>>i&1!=0).map(|i|types[i]).product::<usize>()).collect();
        for mask in 1usize..(1<<15){
            let a:Vec<_>=universe.iter().enumerate().filter_map(|(i,&x)|(mask>>i&1!=0).then_some(x)).collect();
            let r=fixed_type_partition(&a,100).unwrap();
            assert!(r.bins.len()<=2*a.len());
            assert!(conflict_order(*a.iter().max().unwrap(),&r.bins).unwrap().is_some());
        }
    }
    #[test]
    fn matching_objective_and_budget(){
        let a=[6,10,15,30,42,70,105,210];
        let r=fixed_type_partition(&a,100).unwrap();
        // Edges 2-3 and 5-7 have weights 4 and 3;
        // alternative perfect matchings also have total 7.
        assert_eq!(r.savings,7);
        assert_eq!(r.bins.len(),a.iter().map(|&x|Instance::new(&[x]).unwrap().demands.len()).sum::<usize>()-7);
        assert_eq!(fixed_type_partition(&a,0),Err(Error::Budget));
        assert_eq!(fixed_type_partition(&[2,4],100),Err(Error::InvalidInput));
    }
    #[test]
    fn assignment_for_multiple_shifts(){
        let a=[30,42,66,70,105,110,165,210,330];
        let r=fixed_type_partition(&a,1000).unwrap();
        let inst=Instance::new(&a).unwrap();
        let order=conflict_order(inst.m,&r.bins).unwrap().unwrap();
        for l in 0..=100{
            let pos=conflict_assign(inst.m,l,&r.bins,&order).unwrap().into_iter().collect::<BTreeSet<_>>();
            for &(p,d) in &inst.demands{
                assert!(pos.iter().map(|&j|valuation(l+j,p)).sum::<usize>()>=d);
            }
        }
    }
    #[test]
    fn five_type_barrier_for_pairing(){
        // All ten triples on five types: every matching has two edges,
        // each in three triples. Thus the best partition has 24 > 20 bins.
        let p=[2,3,5,7,11];let mut a=vec![];
        for i in 0..5{for j in i+1..5{for k in j+1..5{a.push(p[i]*p[j]*p[k]);}}}
        let r=fixed_type_partition(&a,1000).unwrap();
        assert_eq!((r.savings,r.bins.len()),(6,24));
        assert!(r.bins.len()>2*a.len());
        assert!(conflict_order(*a.iter().max().unwrap(),&r.bins).unwrap().is_some());
    }
}

#[cfg(test)]
mod two_prime_tests {
    use super::*;
    #[test]
    fn hinge_mixed_difference_nonnegative(){
        for x in -20i64..=20{for a in 0..=10{for b in 0..=10{
            let h=|t:i64|t.max(0);
            assert!(h(x+a+b)+h(x)>=h(x+a)+h(x+b));
        }}}
    }
    #[test]
    fn two_prime_majorization_exact_patterns(){
        let primes=[2,3,5,7,11,13];
        let mut cases=0usize;
        for m in 2..=40{
            for (i,&p) in primes.iter().enumerate(){for &q in &primes[i+1..]{
                if q>m{continue;}
                let ps=minimal_patterns(m,p,100000).unwrap();
                let qs=minimal_patterns(m,q,100000).unwrap();
                for (u,v) in [(1,1),(1,2),(2,1),(1,3),(3,1),(0,1),(1,0)]{
                    let mut base:Vec<_>=(1..=m).map(|k|u*valuation(k,p)+v*valuation(k,q)).collect();
                    base.sort_unstable_by(|x,y|y.cmp(x));
                    for a in &ps{for b in &qs{
                        let mut shifted:Vec<_>=a.iter().zip(b).map(|(&x,&y)|u*x+v*y).collect();
                        shifted.sort_unstable_by(|x,y|y.cmp(x));
                        let (mut s,mut t)=(0usize,0usize);
                        for (&x,&y) in base.iter().zip(&shifted){
                            s+=x;t+=y;assert!(s<=t,"M={m}, p={p}, q={q}, weights={u},{v}");
                            cases+=1;
                        }
                    }}
                }
            }}
        }
        assert!(cases>1000000);
        println!("Checked {cases} exact-pattern weighted prefix inequalities");
    }
    #[test]
    fn two_prime_integer_cover_controls(){
        // Exhaustive small subsets whose prime support has size at most two.
        for m in 2usize..=8{
            let inputs:Vec<_>=(2..=m).filter(|&k|{
                let mut x=k;
                for p in [2,3]{while x%p==0{x/=p;}}
                x==1
            }).collect();
            for mask in 1usize..(1usize<<inputs.len()){
                let a:Vec<_>=inputs.iter().enumerate().filter_map(|(i,&x)|(mask>>i&1!=0).then_some(x)).collect();
                let inst=Instance::new(&a).unwrap();
                let result=worst_case(&inst,100000,100000,10000000).unwrap();
                assert!(result.minimum<=a.len()+1);
            }
        }
    }
}

/// The proven two-prime LP/rounding bound. Match disjoint prime pairs,
/// saving max(0, cooccurrence-1) per pair. Does not compute an interval cover.
pub fn variable_pair_bound(a:&[usize],work:usize)->Result<(usize,Vec<(usize,usize)>),Error>{
    pair_bound(a,work,1)
}

/// Exact integer two-prime dominance bound; see INTEGER_DOMINANCE.md.
pub fn integer_pair_bound(a:&[usize],work:usize)->Result<(usize,Vec<(usize,usize)>),Error>{
    pair_bound(a,work,0)
}
fn pair_bound(a:&[usize],mut work:usize,penalty:usize)->Result<(usize,Vec<(usize,usize)>),Error>{
    let inst=Instance::new(a)?;
    let p:Vec<_>=inst.demands.iter().map(|&(p,_)|p).collect();
    if p.len()>20{return Err(Error::Budget);}
    let n=p.len();let mut w=vec![vec![0usize;n];n];let mut count=0usize;
    for &x in a{
        let present:Vec<_>=(0..n).filter(|&i|x%p[i]==0).collect();
        count=count.checked_add(present.len()).ok_or(Error::Overflow)?;
        for (k,&i) in present.iter().enumerate(){for &j in &present[..k]{
            w[i][j]+=1;w[j][i]+=1;
        }}
    }
    for row in &mut w{for x in row{*x=x.saturating_sub(penalty);}}
    fn solve(mask:u32,w:&[Vec<usize>],memo:&mut BTreeMap<u32,(usize,Option<usize>)>,work:&mut usize)->Result<usize,Error>{
        if mask==0{return Ok(0);}
        if let Some(&(v,_))=memo.get(&mask){return Ok(v);}
        *work=work.checked_sub(1).ok_or(Error::Budget)?;
        let i=mask.trailing_zeros() as usize;let rest=mask&!(1<<i);
        let mut best=(solve(rest,w,memo,work)?,None);
        let mut rem=rest;
        while rem!=0{let j=rem.trailing_zeros() as usize;rem&=rem-1;
            if w[i][j]>0{
                let v=solve(rest&!(1<<j),w,memo,work)?.checked_add(w[i][j]).ok_or(Error::Overflow)?;
                if v>best.0{best=(v,Some(j));}
            }
        }
        memo.insert(mask,best);Ok(best.0)
    }
    let mut mask=(1u32<<n)-1;let mut memo=BTreeMap::new();
    let savings=solve(mask,&w,&mut memo,&mut work)?;
    let mut pairs=vec![];
    while mask!=0{let i=mask.trailing_zeros() as usize;let j=memo[&mask].1;mask&=!(1<<i);
        if let Some(j)=j{pairs.push((p[i],p[j]));mask&=!(1<<j);}
    }
    Ok(((count-savings).min(inst.m),pairs))
}

#[cfg(test)]
mod integer_frontier_tests{
    use super::*;
    // Each cell (r,p) is max q-valuation over exactly r columns,
    // with p-valuation at least p. None means infeasible.
    fn frontier(a:&[usize],b:&[usize],pmax:usize)->Vec<i64>{
        let m=a.len();let w=pmax+1;
        let mut t=vec![-1i64;(m+1)*w];t[0]=0;
        for i in 0..m{
            for r in (1..=i+1).rev(){for p in 0..=pmax{
                let q=t[(r-1)*w+p];
                if q>=0{let j=r*w+(p+a[i]).min(pmax);t[j]=t[j].max(q+b[i] as i64);}
            }}
        }
        for r in 0..=m{for p in (0..pmax).rev(){let j=r*w+p;t[j]=t[j].max(t[j+1]);}}
        t
    }
    #[test]
    fn integer_two_prime_frontier_diagnostic(){
        let primes=[2,3,5,7,11,13,17,19];
        let mut profiles=0;let mut cells=0;
        for m in 2..=24{for (i,&p) in primes.iter().enumerate(){for &q in &primes[i+1..]{
            if q>m{continue;}
            let a:Vec<_>=(1..=m).map(|k|valuation(k,p)).collect();
            let b:Vec<_>=(1..=m).map(|k|valuation(k,q)).collect();
            let pmax=a.iter().sum();let base=frontier(&a,&b,pmax);
            let ps=minimal_patterns(m,p,100000).unwrap();
            let qs=minimal_patterns(m,q,100000).unwrap();
            for x in &ps{for y in &qs{
                let t=frontier(x,y,pmax);
                assert!(t.iter().zip(&base).all(|(&x,&y)|x>=y),"M={m}, p={p}, q={q}");
                profiles+=1;cells+=t.len();
            }}
        }}}
        assert_eq!((profiles,cells),(49012,10418866));
    }
    #[test]
    fn variable_matching_bound_controls(){
        let a=[6,12,18,30,45,60,90,150];
        let (bound,pairs)=variable_pair_bound(&a,1000).unwrap();
        assert!(bound<=2*a.len()+2);
        assert!(!pairs.is_empty());
        let inst=Instance::new(&a).unwrap();
        let d:Vec<_>=inst.demands.iter().map(|&(_,v)|v).collect();
        for l in 0..=20{
            let cols=inst.direct_columns(l).unwrap();
            assert!(min_cover(&cols,&d,&mut 10000000).unwrap()<=bound);
        }
        assert_eq!(variable_pair_bound(&a,0),Err(Error::Budget));
        assert_eq!(variable_pair_bound(&[2,2],100),Err(Error::InvalidInput));
    }
}

#[cfg(test)]
mod bruhat_tests{
    use super::*;
    type P=(i32,i32);
    fn lift(a:&[P],b:&[P])->(Vec<i32>,Vec<i32>,Vec<usize>){
        let mut v=a.to_vec();
        for &(x,y) in b{v.push((x,-1));v.push((-1,y));}
        v.sort_unstable();
        let x=v.iter().map(|p|p.0).collect::<Vec<_>>();
        let mut ix:Vec<_>=(0..v.len()).collect();ix.sort_unstable_by_key(|&i|(v[i].1,i));
        let y=ix.iter().map(|&i|v[i].1).collect::<Vec<_>>();
        let mut w=vec![0;v.len()];
        for (j,&i) in ix.iter().enumerate(){w[i]=j;}
        (x,y,w)
    }
    fn ranks(w:&[usize])->Vec<i32>{
        let n=w.len();let mut r=vec![0;n*n];
        for i in 0..n{for j in 0..n{
            r[i*n+j]=if i==0{0}else{r[(i-1)*n+j]}+i32::from(w[i]<=j);
        }}
        r
    }
    fn sums(x:&[i32],y:&[i32],w:&[usize],mask:usize)->(i32,i32){
        let mut s=(0,0);
        for i in 0..w.len(){if mask>>i&1!=0{
            assert!(x[i]>=0&&y[w[i]]>=0);
            s.0+=x[i];s.1+=y[w[i]];
        }}
        s
    }
    fn replay(a:&[P],b:&[P]){
        let (x,y,mut w)=lift(a,b);let (xx,yy,v)=lift(b,a);
        assert_eq!(x,xx);assert_eq!(y,yy);
        let n=w.len();let mut r=ranks(&w);let t=ranks(&v);
        assert!(r.iter().zip(&t).all(|(a,b)|a<=b));
        let real:Vec<_>=(0..n).filter(|&i|x[i]>=0&&y[w[i]]>=0).collect();
        let mut selections:Vec<_>=(0usize..1<<real.len()).map(|s|{
            let mask=real.iter().enumerate().filter(|&(i,_)|s>>i&1!=0).fold(0usize,|v,(_,&i)|v|(1<<i));
            (mask,sums(&x,&y,&w,mask))
        }).collect();
        let mut steps=0;
        while w!=v{
            let mut chosen=None;
            'find:for i in 0..n{for j in i+1..n{
                if w[i]<=w[j]{continue;}
                if (i..j).all(|k|(w[j]..w[i]).all(|l|r[k*n+l]<t[k*n+l])){
                    chosen=Some((i,j));break 'find;
                }
            }}
            let (i,j)=chosen.expect("Bruhat rank step exists");
            for k in i..j{for l in w[j]..w[i]{r[k*n+l]+=1;}}
            w.swap(i,j);
            for (mask,original) in &mut selections{
                if *mask>>i&1!=0&&*mask>>j&1==0{*mask^=(1<<i)|(1<<j);}
                let now=sums(&x,&y,&w,*mask);assert!(now.0>=original.0&&now.1>=original.1);
                *original=now;
            }
            assert_eq!((0..n).filter(|&i|x[i]>=0&&y[w[i]]>=0).count(),a.len());
            steps+=1;assert!(steps<=n*(n-1)/2);
        }
        assert_eq!(r,t);
        let mut decoded:Vec<_>=(0..n).filter(|&i|x[i]>=0&&y[w[i]]>=0).map(|i|(x[i],y[w[i]])).collect();
        decoded.sort_unstable();let mut target=b.to_vec();target.sort_unstable();
        assert_eq!(decoded,target);
    }
    #[test]
    fn exhaustive_small_bruhat_exchange(){
        fn gen(left:usize,start:usize,v:&mut Vec<P>,out:&mut Vec<Vec<P>>){
            if left==0{out.push(v.clone());return;}
            for i in start..9{v.push(((i/3) as i32,(i%3) as i32));gen(left-1,i,v,out);v.pop();}
        }
        let mut lists=vec![];gen(4,0,&mut vec![],&mut lists);
        let counts:Vec<Vec<_>>=lists.iter().map(|a|(0..9).map(|i|a.iter().filter(|&&(x,y)|x>=i/3&&y>=i%3).count()).collect()).collect();
        let mut tested=0;
        for (i,a) in lists.iter().enumerate(){for (j,b) in lists.iter().enumerate(){
            if counts[i].iter().zip(&counts[j]).all(|(x,y)|x<=y){replay(a,b);tested+=1;}
        }}
        assert_eq!((lists.len(),tested),(495,50267));
    }
    #[test]
    fn exact_pair_bound_controls(){
        let a=[6,12,18,30,45,60,90,150];
        let (b,_)=integer_pair_bound(&a,1000).unwrap();
        let (old,_)=variable_pair_bound(&a,1000).unwrap();
        assert!(b<old);
        let inst=Instance::new(&a).unwrap();
        let d:Vec<_>=inst.demands.iter().map(|&(_,v)|v).collect();
        for l in 0..=20{
            assert!(min_cover(&inst.direct_columns(l).unwrap(),&d,&mut 10000000).unwrap()<=b);
        }
        assert_eq!(integer_pair_bound(&[2,2],100),Err(Error::InvalidInput));
    }
}

#[cfg(test)]
mod three_prime_barrier_tests {
    use super::*;
    #[test]
    fn abstract_upper_orthant_not_integer_dominance() {
        let x=[[0,0,0],[0,1,1],[1,0,1],[1,1,0]];
        let y=[[1,1,1],[1,0,0],[0,1,0],[0,0,1]];
        for a in 0..=1{for b in 0..=1{for c in 0..=1{
            let count=|z:&[[usize;3]]|z.iter().filter(|v|v[0]>=a&&v[1]>=b&&v[2]>=c).count();
            assert!(count(&x)<=count(&y));
        }}}
        let x=x.into_iter().map(|v|v.to_vec()).collect::<Vec<_>>();
        let y=y.into_iter().map(|v|v.to_vec()).collect::<Vec<_>>();
        assert_eq!(subset_oracle(&x,&[2,2,2]).unwrap(),3);
        assert_eq!(subset_oracle(&y,&[2,2,2]).unwrap(),4);
    }
    #[test]
    fn actual_interval_three_prime_barrier() {
        let a=Instance::new(&[6,9,10,12,15]).unwrap();
        assert_eq!(a.demands,vec![(2,4),(3,5),(5,2)]);
        let cols=a.direct_columns(2304).unwrap();
        let expected=[[0,0,1],[1,0,0],[0,1,0],[2,0,0],[0,0,0],
            [1,1,1],[0,0,0],[3,0,0],[0,2,0],[1,0,0],
            [0,0,1],[2,1,0],[0,0,0],[1,0,0],[0,1,0]];
        assert_eq!(cols,expected.into_iter().map(|v|v.to_vec()).collect::<Vec<_>>());
        assert_eq!(subset_oracle(&cols,&[4,5,2]).unwrap(),6);
        assert_eq!(min_cover(&cols,&[4,5,2],&mut 100000).unwrap(),6);
        let chosen=[1,2,3,6,9,12];
        for (i,&d) in [4,5,2].iter().enumerate(){
            assert!(chosen.iter().map(|&j|cols[j-1][i]).sum::<usize>()>=d);
        }
        // Check the 5-position obstruction directly:
        // demand 5 for p=3 forces at least four 3-multiples,
        // while demand 2 for p=5 forces a second position beyond 6.
        for mask in 0usize..1<<15 {
            if mask.count_ones()>5{continue;}
            let sums=(0..3).map(|k|(0..15).filter(|&j|mask>>j&1!=0).map(|j|cols[j][k]).sum::<usize>()).collect::<Vec<_>>();
            assert!(sums[0]<4||sums[1]<5||sums[2]<2);
        }
    }
}

/// Optimize singleton/pair grouping using exact minimum covers in [1,M],
/// rather than counting input support incidences. By integer dominance
/// these costs are valid for every interval of length M.
pub fn surrogate_pair_bound(a:&[usize],mut work:usize)->Result<(usize,Vec<(usize,usize)>),Error>{
    let inst=Instance::new(a)?;
    let n=inst.demands.len();
    if n>20{return Err(Error::Budget);}
    let mut c=vec![0usize;n];
    let mut w=vec![vec![0usize;n];n];
    for (i,&(p,d)) in inst.demands.iter().enumerate(){
        // Charge all generated columns to the shared budget.
        work=work.checked_sub(inst.m).ok_or(Error::Budget)?;
        let mut v:Vec<_>=(1..=inst.m).map(|k|valuation(k,p)).collect();
        v.sort_unstable_by(|a,b|b.cmp(a));
        let mut s=0usize;
        for x in v{if s>=d{break;}s=s.saturating_add(x);c[i]+=1;}
        if s<d{return Err(Error::Infeasible);}
    }
    for i in 0..n{for j in 0..i{
        let (p,d)=inst.demands[i];let (q,e)=inst.demands[j];
        work=work.checked_sub(inst.m).ok_or(Error::Budget)?;
        let cols:Vec<_>=(1..=inst.m).map(|k|vec![valuation(k,p),valuation(k,q)]).collect();
        let cost=min_cover(&cols,&[d,e],&mut work)?;
        let saving=c[i].checked_add(c[j]).ok_or(Error::Overflow)?.checked_sub(cost).ok_or(Error::Infeasible)?;
        w[i][j]=saving;w[j][i]=saving;
    }}
    fn solve(mask:u32,w:&[Vec<usize>],memo:&mut BTreeMap<u32,(usize,Option<usize>)>,work:&mut usize)->Result<usize,Error>{
        if mask==0{return Ok(0);}
        if let Some(&(v,_))=memo.get(&mask){return Ok(v);}
        *work=work.checked_sub(1).ok_or(Error::Budget)?;
        let i=mask.trailing_zeros() as usize;let rest=mask&!(1<<i);
        let mut best=(solve(rest,w,memo,work)?,None);
        let mut rem=rest;
        while rem!=0{let j=rem.trailing_zeros() as usize;rem&=rem-1;
            if w[i][j]>0{
                let s=solve(rest&!(1<<j),w,memo,work)?.checked_add(w[i][j]).ok_or(Error::Overflow)?;
                if s>best.0{best=(s,Some(j));}
            }
        }
        memo.insert(mask,best);Ok(best.0)
    }
    let mut mask=(1u32<<n)-1;let mut memo=BTreeMap::new();
    let saving=solve(mask,&w,&mut memo,&mut work)?;
    let mut pairs=vec![];
    while mask!=0{let i=mask.trailing_zeros() as usize;let j=memo[&mask].1;mask&=!(1<<i);
        if let Some(j)=j{pairs.push((inst.demands[i].0,inst.demands[j].0));mask&=!(1<<j);}
    }
    let total=c.into_iter().try_fold(0usize,|s,x|s.checked_add(x)).ok_or(Error::Overflow)?;
    Ok(((total-saving).min(inst.m),pairs))
}

#[cfg(test)]
mod surrogate_tests{
    use super::*;
    #[test]
    fn five_type_barrier_overcome(){
        let a=[30,42,66,70,110,154,105,165,231,385];
        assert_eq!(integer_pair_bound(&a,1000).unwrap().0,24);
        let (bound,pairs)=surrogate_pair_bound(&a,1000000).unwrap();
        assert_eq!(bound,9);assert_eq!(pairs.len(),2);
    }
    #[test]
    fn small_shift_controls(){
        for a in [vec![6,9,10,12,15],vec![2,3,6],vec![4,6,8],vec![10,15,21,35]]{
            let (b,_)=surrogate_pair_bound(&a,1000000).unwrap();
            let (old,_)=integer_pair_bound(&a,1000000).unwrap();
            assert!(b<=old);
            let inst=Instance::new(&a).unwrap();
            let d:Vec<_>=inst.demands.iter().map(|&(_,d)|d).collect();
            for l in 0..=20{
                assert!(min_cover(&inst.direct_columns(l).unwrap(),&d,&mut 10000000).unwrap()<=b);
            }
        }
        assert_eq!(surrogate_pair_bound(&[6,10],0),Err(Error::Budget));
    }
}

/// Block plus independent prime repairs. Result is a valid cover, not an optimum.
/// Use any initial k positions, then add largest available valuations for each
/// deficit; already selected positions count toward every later demand.
pub fn block_repair(a:&Instance,start:usize,k:usize)->Result<Vec<usize>,Error>{
    if k>a.m{return Err(Error::InvalidInput);}
    start.checked_add(a.m).ok_or(Error::Overflow)?;
    let cols=a.direct_columns(start)?;
    let mut selected=vec![false;a.m];
    selected[..k].fill(true);
    for (i,&(_,d)) in a.demands.iter().enumerate(){
        let mut sum=cols.iter().zip(&selected).filter(|(_,s)|**s)
            .fold(0usize,|s,(v,_)|s.saturating_add(v[i]));
        if sum>=d{continue;}
        let mut candidates:Vec<_>=(0..a.m).filter(|&j|!selected[j]&&cols[j][i]>0).collect();
        candidates.sort_unstable_by(|&j,&l|cols[l][i].cmp(&cols[j][i]).then(j.cmp(&l)));
        for j in candidates{
            if sum>=d{break;}
            selected[j]=true;
            sum=sum.saturating_add(cols[j][i]);
        }
        if sum<d{return Err(Error::Infeasible);}
    }
    Ok(selected.into_iter().enumerate().filter_map(|(j,s)|s.then_some(j+1)).collect())
}

/// Uniform bound via counts of input multiples above the guaranteed block counts.
/// The sum of positive per-power discrepancies bounds the sum of valuation
/// deficits; no assumption that valuations at different primes are independent.
pub fn discrepancy_bound(a:&[usize],k:usize)->Result<usize,Error>{
    let inst=Instance::new(a)?;
    if k>inst.m{return Err(Error::InvalidInput);}
    let mut cost=k;
    for &(p,_) in &inst.demands{
        let mut q=p;
        loop{
            let count=a.iter().filter(|&&x|x%q==0).count();
            cost=cost.checked_add(count.saturating_sub(k/q)).ok_or(Error::Overflow)?;
            if q>inst.m/p{break;}
            q*=p;
        }
    }
    Ok(cost.min(inst.m))
}
#[cfg(test)]
mod block_repair_tests{
    use super::*;
    #[test]
    fn primitive_progression_uniform_bound(){
        let mut checked=0;
        for (first,step) in [(2,1),(4,3),(5,4),(7,6),(11,10)]{
            for n in 2..=20{
                let a:Vec<_>=(0..n).map(|i|first+i*step).collect();
                let inst=Instance::new(&a).unwrap();
                let mut powers=0;
                for &(p,_) in &inst.demands{
                    let mut q=p;
                    loop{
                        powers+=1;
                        assert!(a.iter().filter(|&&x|x%q==0).count()<=n/q+1);
                        if q>inst.m/p{break;}q*=p;
                    }
                }
                let bound=discrepancy_bound(&a,n).unwrap();
                assert!(bound<=n+powers);
                for l in 0..=30{
                    let selected=block_repair(&inst,l,n).unwrap();
                    assert!(selected.len()<=bound);
                    for &(p,d) in &inst.demands{
                        assert!(selected.iter().map(|&j|valuation(l+j,p)).sum::<usize>()>=d);
                    }
                    checked+=1;
                }
            }
        }
        assert_eq!(checked,2945);
    }
    #[test]
    fn general_discrepancy_repair_control(){
        for mask in 1usize..1<<7{
            let a:Vec<_>=(2..=8).filter(|&x|mask>>(x-2)&1!=0).collect();
            let inst=Instance::new(&a).unwrap();
            for k in 0..=inst.m{
                let bound=discrepancy_bound(&a,k).unwrap();
                for l in 0..=8{
                    let pos=block_repair(&inst,l,k).unwrap();
                    assert!(pos.len()<=bound);
                    for &(p,d) in &inst.demands{
                        assert!(pos.iter().map(|&j|valuation(l+j,p)).sum::<usize>()>=d);
                    }
                }
            }
        }
        let a=Instance::new(&[6,10]).unwrap();
        assert_eq!(block_repair(&a,usize::MAX,2),Err(Error::Overflow));
        assert_eq!(block_repair(&a,0,11),Err(Error::InvalidInput));
    }
}
