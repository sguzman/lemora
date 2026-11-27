//! Bounded exact search of the fixed-base excess-630 construction.
//! Overflow, node/probe cap, or a failed invariant is INCONCLUSIVE.
use std::collections::BTreeSet;
const A:u128=32656;
const B:u128=32865;
const C:u128=105;
#[derive(Debug,Default)]
struct Stats {nodes:u64,probes:u64,pruned:u64,depth:usize,found:Vec<u128>}
struct Search { stats:Stats, node_cap:u64, probe_cap:u64,
    seen:BTreeSet<(u128,Vec<u128>,usize,u128)> }
type R<T>=Result<T,&'static str>;
fn mul(a:u128,b:u128)->R<u128>{a.checked_mul(b).ok_or("overflow")}
fn add(a:u128,b:u128)->R<u128>{a.checked_add(b).ok_or("overflow")}
impl Search{
    fn probe(&mut self)->R<()>{
        if self.stats.probes>=self.probe_cap{return Err("prime probe budget");}
        self.stats.probes+=1;Ok(())
    }
    fn prime(&mut self,q:u128)->R<bool>{
        let mut d=3;
        while d<=q/d{
            self.probe()?;
            if q%d==0{return Ok(false);}
            d+=2;
        }
        Ok(true)
    }
    fn walk(&mut self,u:u128,s:u128,ps:Vec<u128>,r:usize,last:u128,depth:usize)->R<()>{
        if self.stats.nodes>=self.node_cap{return Err("node budget");}
        self.stats.nodes+=1;
        self.stats.depth=self.stats.depth.max(depth);
        if !self.seen.insert((u,ps.clone(),r,last)){return Ok(());}
        let(mut lo_u,mut lo_s)=(u,s);
        for &p in &ps{lo_u=mul(lo_u,p)?;lo_s=mul(lo_s,p+1)?;}
        if mul(A,lo_s)?>add(mul(B,lo_u)?,C)?{
            self.stats.pruned+=1;return Ok(());
        }
        if ps.is_empty()&&r==0{
            if mul(A,s)?==add(mul(B,u)?,C)?{self.stats.found.push(u);}
            return Ok(());
        }
        let(mut n,mut d)=(s,u);
        for &p in &ps{n=mul(n,p)?;d=mul(d,p-1)?;}
        let(an,bd)=(mul(A,n)?,mul(B,d)?);
        if an==bd{return Err("unexpected equality");}
        if an<bd{
            if r==0{return Ok(());}
            let bound=(mul(r as u128,bd)?-1)/(bd-an);
            let mut q=add(last,2)?;
            while q<=bound{
                self.probe()?;
                if self.prime(q)?{
                    let mut next=ps.clone();next.push(q);
                    self.walk(u,s,next,r-1,q,depth+1)?;
                }
                q=add(q,2)?;
            }
        }else{
            if ps.is_empty(){return Ok(());}
            let mut h=0;
            for &p in &ps{h=add(h,n/p)?;}
            let bound=add(mul(A,h)?,mul(C,d)?)?/(an-bd);
            for (i,&p) in ps.iter().enumerate(){
                let mut next=ps.clone();next.remove(i);
                let(mut v,mut sp)=(p,p+1);
                while v<=bound{
                    self.walk(mul(u,v)?,mul(s,sp)?,next.clone(),r,last,depth+1)?;
                    if v>bound/p{break;}
                    v=mul(v,p)?;sp=add(sp,v)?;
                }
            }
        }
        Ok(())
    }
}
#[test]
fn bounded_fixed_base_experiment(){
    for k in 4..=7{
        let mut s=Search{stats:Stats::default(),node_cap:50_000,
            probe_cap:1_000_000,seen:BTreeSet::new()};
        let outcome=s.walk(1,1,vec![],k,629,0);
        println!("k={k} outcome={outcome:?} stats={:?} unique={}",s.stats,s.seen.len());
        if k==4{assert_eq!(outcome,Ok(()));assert_eq!(s.stats.nodes,1);}
        // Larger k are diagnostic: do not convert an inconclusive
        // result or a partial scan into a negative mathematical claim.
        assert!(s.stats.found.is_empty());
    }
}
