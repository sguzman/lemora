//! Exact terminal path spectra for a two-edge cut.
use super::{Graph,Outcome};

impl Graph{
    // Bit l means a simple terminal path of l edges exists.
    // None means the search budget was exhausted, never an empty spectrum.
    pub(super) fn terminal_lengths(&self,a:usize,b:usize,mut budget:u64)->Option<u64>{
        assert!(a<self.adj.len()&&b<self.adj.len()&&a!=b);
        fn visit(g:&Graph,v:usize,b:usize,seen:u64,l:usize,
                 budget:&mut u64,out:&mut u64)->Option<()>{
            if *budget==0{return None;}
            *budget-=1;
            if v==b{*out|=1u64<<l;return Some(());}
            let mut next=g.adj[v]&!seen;
            while next!=0{
                let u=next.trailing_zeros() as usize;
                next&=next-1;
                visit(g,u,b,seen|(1<<u),l+1,budget,out)?;
            }
            Some(())
        }
        let mut out=0;
        visit(self,a,b,1<<a,0,&mut budget,&mut out)?;
        Some(out)
    }
}
fn crossing_dyadic(a:u64,b:u64)->Option<(usize,usize)>{
    for i in 1..64{if a&(1u64<<i)==0{continue;}
        for j in 1..64{if b&(1u64<<j)==0{continue;}
            let len:usize=i+j+2;
            if len>=4&&len.is_power_of_two(){return Some((i,j));}
        }
    }
    None
}
fn path(n:usize)->Graph{
    Graph::new(n,&(1..n).map(|i|(i-1,i)).collect::<Vec<_>>()).unwrap()
}
#[test]
fn path_gluing_controls(){
    for a in 2..=16usize{for b in 2..=16usize{
        let g=path(a);let h=path(b);
        let pa=g.terminal_lengths(0,a-1,1000).unwrap();
        let pb=h.terminal_lengths(0,b-1,1000).unwrap();
        assert_eq!(pa,1<<(a-1));assert_eq!(pb,1<<(b-1));
        let mut edges:Vec<_>=(1..a).map(|i|(i-1,i)).collect();
        edges.extend((1..b).map(|i|(a+i-1,a+i)));
        edges.extend([(0,a),(a-1,a+b-1)]);
        let joined=Graph::new(a+b,&edges).unwrap();
        let found=matches!(joined.search(100_000),Outcome::Found(_));
        assert_eq!(crossing_dyadic(pa,pb).is_some(),found);
        assert_eq!(found,(a+b).is_power_of_two());
    }}
}
#[test]
fn terminal_spectra_and_budget(){
    let g=Graph::new(5,&[(0,1),(1,4),(0,2),(2,3),(3,4),(0,4)]).unwrap();
    assert_eq!(g.terminal_lengths(0,4,1000),Some((1<<1)|(1<<2)|(1<<3)));
    assert_eq!(g.terminal_lengths(0,4,0),None);
    assert_eq!(Graph::new(2,&[]).unwrap().terminal_lengths(0,1,100),Some(0));
    assert_eq!(crossing_dyadic(1<<3,1<<3),Some((3,3)));
    assert_eq!(crossing_dyadic(1<<3,1<<7),None);
}
#[test]
fn exhaustive_small_two_cut_gluing(){
    // Two 4-vertex sides; all 64 edge subsets per side.
    // This validates a composition identity, not a frontier search.
    let e=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
    let sides:Vec<_>=(0..64u64).map(|m|{
        let es:Vec<_>=e.iter().enumerate().filter(|(i,_)|m&(1<<i)!=0).map(|(_,p)|*p).collect();
        let g=Graph::new(4,&es).unwrap();
        let lengths=g.terminal_lengths(0,3,1000).unwrap();
        let local=matches!(g.search(1000),Outcome::Found(_));
        (es,lengths,local)
    }).collect();
    for (ae,a,alocal) in &sides{for (be,b,blocal) in &sides{
        let mut edges=ae.clone();
        edges.extend(be.iter().map(|&(u,v)|(u+4,v+4)));
        edges.extend([(0,4),(3,7)]);
        let g=Graph::new(8,&edges).unwrap();
        let expected=*alocal||*blocal||crossing_dyadic(*a,*b).is_some();
        match g.search(100_000){
            Outcome::Found(p)=>{assert!(expected);assert!(g.validates(&p));}
            Outcome::Absent=>assert!(!expected),
            Outcome::Inconclusive=>panic!("budget exhausted"),
        }
    }}
}

/* A simple cycle crosses a three-edge cut exactly twice, if at all.
   Pair order is (0,1), (0,2), (1,2), with labels aligned across cut. */
const PAIRS:[(usize,usize);3]=[(0,1),(0,2),(1,2)];
fn triple_spectra(g:&Graph,t:[usize;3])->Option<[u64;3]>{
    assert!(t[0]!=t[1]&&t[0]!=t[2]&&t[1]!=t[2]);
    let mut out=[0;3];
    for (i,(a,b)) in PAIRS.into_iter().enumerate(){
        out[i]=g.terminal_lengths(t[a],t[b],100_000)?;
    }
    Some(out)
}
fn three_cut_crossing(a:[u64;3],b:[u64;3])->bool{
    (0..3).any(|i|crossing_dyadic(a[i],b[i]).is_some())
}
#[test]
fn exhaustive_three_cut_composition(){
    let e=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
    let sides:Vec<_>=(0..64u64).map(|m|{
        let es:Vec<_>=e.iter().enumerate().filter(|(i,_)|m&(1<<i)!=0).map(|(_,p)|*p).collect();
        let g=Graph::new(4,&es).unwrap();
        let spectra=triple_spectra(&g,[0,1,2]).unwrap();
        let local=matches!(g.search(1000),Outcome::Found(_));
        (es,spectra,local)
    }).collect();
    for (ae,a,alocal) in &sides{for (be,b,blocal) in &sides{
        let mut edges=ae.clone();
        edges.extend(be.iter().map(|&(u,v)|(u+4,v+4)));
        edges.extend([(0,4),(1,5),(2,6)]);
        let g=Graph::new(8,&edges).unwrap();
        let expected=*alocal||*blocal||three_cut_crossing(*a,*b);
        match g.search(100_000){
            Outcome::Found(p)=>{assert!(expected);assert!(g.validates(&p));}
            Outcome::Absent=>assert!(!expected),
            Outcome::Inconclusive=>panic!("budget exhausted"),
        }
    }}
}
#[test]
fn closure_length_arithmetic(){
    for k in 2..=5{for l in 2..=5{
        let p=(1usize<<k)-2;
        let q=(1usize<<l)-2;
        assert!(!(p+q+2).is_power_of_two());
        let p=(1usize<<k)-1;
        let q=(1usize<<l)-1;
        assert_eq!((p+q+2).is_power_of_two(),k==l);
        let q=(1usize<<k);
        assert!((p-1+q+2).is_power_of_two());
    }}
}

/* If all shifted terminal lengths belong to [a,b] with b<2a,
   find a ring size m>=3 whose whole crossing window lies strictly
   between adjacent powers. No graph existence is assumed here. */
fn narrow_ring(a:u64,b:u64)->Option<(u64,u64)>{
    if a==0||b<a||u128::from(b)>=2*u128::from(a){return None;}
    let mut p=4u64;
    loop{
        let m=p/a+1;
        if m>=3&&u128::from(m)*u128::from(b)<2*u128::from(p){return Some((m,p));}
        p=p.checked_mul(2)?;
    }
}
#[test]
fn narrow_ring_arithmetic(){
    for a in 2..=128u64{for b in a..2*a{
        let (m,p)=narrow_ring(a,b).unwrap();
        assert!(m>=3&&p.is_power_of_two());
        assert!(p<m*a&&m*b<2*p);
    }}
    assert_eq!(narrow_ring(2,4),None);
    assert_eq!(narrow_ring(3,2),None);
}
#[test]
fn cyclic_path_composition_controls(){
    // Simple paths are not admissible cubic two-port blocks.
    // They test only the cycle-lifting identity on exact rings.
    for n in 2..=8usize{
        for copies in 3..=64/n{
            let mut es=vec![];
            for c in 0..copies{
                for i in 1..n{es.push((c*n+i-1,c*n+i));}
                es.push((c*n+n-1,((c+1)%copies)*n));
            }
            let g=Graph::new(n*copies,&es).unwrap();
            let expected=(n*copies).is_power_of_two();
            match g.search(100000){
                Outcome::Found(p)=>{assert!(expected);assert!(g.validates(&p));}
                Outcome::Absent=>assert!(!expected),
                Outcome::Inconclusive=>panic!("budget exhausted"),
            }
        }
    }
}

fn gcd(mut a:usize,mut b:usize)->usize{
    while b!=0{(a,b)=(b,a%b);}
    a
}
// Exact iterated sumset for bounded synthetic controls.
fn sumset_step(old:&[bool],a:&[usize])->Vec<bool>{
    let mut out=vec![false;old.len()+a.iter().max().unwrap()];
    for (i,&v) in old.iter().enumerate(){
        if v{for &j in a{out[i+j]=true;}}
    }
    out
}
#[test]
fn sumset_saturation_controls(){
    // All normalized subsets of [0,D] containing endpoints, gcd=1.
    // At most 255 subsets per D, no graph existence claim.
    for d in 1..=9usize{
        for mask in 0..(1usize<<(d-1)){
            let mut a=vec![0,d];
            a.extend((1..d).filter(|&i|mask&(1<<(i-1))!=0));
            if a.iter().copied().fold(0,gcd)!=1{continue;}
            let c=d*(d-1);
            let mut sums=vec![true];
            for m in 1..=2*d+5{
                sums=sumset_step(&sums,&a);
                if m*d>=2*c{
                    assert!((c..=m*d-c).all(|i|sums[i]));
                }
            }
        }
    }
}
#[test]
fn broad_ring_cutoff_controls(){
    // A is a shifted terminal spectrum, synthetically chosen.
    for a in 2..=6usize{
        for b in 2*a+1..=2*a+4{
            for middle in a+1..b{
                let d=gcd(b-a,middle-a);
                if !d.is_power_of_two()||a%d!=0{continue;}
                let width=(b-a)/d;
                let c=width*(width-1);
                let m=(3*d*c).div_ceil(b-2*a).max(3);
                let norm=[0,(middle-a)/d,width];
                let mut sums=vec![true];
                for _ in 0..m{sums=sumset_step(&sums,&norm);}
                let lo=m*a+d*c;
                let hi=m*b-d*c;
                assert!(hi>=2*lo);
                let p=lo.next_power_of_two();
                assert!(p>=4&&p<=hi&&p%d==0);
                assert!(sums[(p-m*a)/d]);
            }
        }
    }
}

fn reachable_fringe(gens:&[usize],limit:usize)->Vec<bool>{
    let mut reachable=vec![false;limit+1];
    reachable[0]=true;
    for i in 1..=limit{
        reachable[i]=gens.iter().any(|&g|g>0&&g<=i&&reachable[i-g]);
    }
    reachable
}
#[test]
fn critical_ratio_fringe(){
    // Synthetic spectra only; all subsets of [a,2a] containing endpoints.
    for a in 2..=8usize{
        for mask in 0..(1usize<<(a-1)){
            let mut t=vec![0,a];
            t.extend((1..a).filter(|&i|mask&(1<<(i-1))!=0));
            let d=t.iter().copied().fold(0,gcd);
            if !d.is_power_of_two(){continue;}
            let width=a/d;
            let c=width*(width-1)*d;
            let lo=reachable_fringe(&t,c);
            let reflected:Vec<_>=t.iter().map(|&i|a-i).collect();
            let hi=reachable_fringe(&reflected,c);
            let mut sums=vec![true];
            for m in 1..=2*c+6{
                sums=sumset_step(&sums,&t);
                if m<c.max(3){continue;}
                for x in (0..=m*a).step_by(d){
                    let deficit=m*a-x;
                    let predicted=if x<c{lo[x]}else if deficit<c{hi[deficit]}else{true};
                    assert_eq!(sums[x],predicted);
                }
            }
        }
    }
    // A={5,7,10}: powers congruent 1 or 3 mod 5 give missing lower fringe.
    let lo=reachable_fringe(&[0,2,5],4);
    assert!(!lo[1]&&!lo[3]);
    for k in 4..=12{
        let p=1usize<<k;
        let m=p/5;
        let r=p%5;
        if !lo[r]{
            let mut sums=vec![true];
            for _ in 0..m{sums=sumset_step(&sums,&[0,2,5]);}
            assert!(!sums[r]);
            assert!(5*m<p&&p<10*m&&10*m<2*p);
        }
    }
}
