use std::{env,process};
mod weighted;
mod transport;
#[cfg(test)]
mod region;
#[cfg(test)]
mod convex;
#[cfg(test)]
mod exceptional;
#[cfg(test)]
mod two_exceptions;
#[cfg(test)]
mod three_exceptions;
#[cfg(test)]
mod heavy_patterns;
#[cfg(test)]
mod clebsch;

const MAX_N: usize = 20;
#[derive(Clone,Debug)]
struct Graph { adj: Vec<u64> }

impl Graph {
    fn new(n:usize, edges:&[(usize,usize)]) -> Result<Self,&'static str> {
        if n>MAX_N {return Err("vertex budget exceeded");}
        let mut adj=vec![0;n];
        for &(u,v) in edges {
            if u>=n || v>=n || u==v {return Err("invalid edge");}
            if adj[u]&(1<<v)!=0 {return Err("duplicate edge");}
            adj[u]|=1<<v; adj[v]|=1<<u;
        }
        Ok(Self{adj})
    }
    fn triangle(&self)->bool {
        self.adj.iter().enumerate().any(|(u,&a)| {
            (u+1..self.adj.len()).any(|v| a&(1<<v)!=0 && a&self.adj[v]!=0)
        })
    }
    fn count(&self,s:u64)->u32 {
        self.adj.iter().enumerate().filter(|(u,_)|s&(1<<u)!=0)
            .map(|(_,a)|(a&s).count_ones()).sum::<u32>()/2
    }
    fn min_half(&self)->(u32,u64) {
        let n=self.adj.len();
        let mut best=(u32::MAX,0);
        // Enumerate every exact floor-half. Edge monotonicity then handles larger sets.
        for s in 0..(1u64<<n) {
            if s.count_ones() as usize!=n/2 {continue;}
            let e=self.count(s);
            if e<best.0 {best=(e,s);}
        }
        best
    }
    fn counterexample(&self)->bool {
        !self.triangle() && 50*u64::from(self.min_half().0)>(self.adj.len() as u64).pow(2)
    }
}
fn main() {
    let args:Vec<_>=env::args().skip(1).collect();
    if args.first().map(String::as_str)==Some("weighted") {
        let parse=|| -> Result<(Graph,Vec<u64>),&'static str> {
            let ws:Vec<u64>=args.get(1).ok_or("usage: weighted w1,w2,... [u:v ...]")?.split(',').map(|x|x.parse().map_err(|_|"invalid weight")).collect::<Result<_,_>>()?;
            let es:Vec<(usize,usize)>=args.iter().skip(2).map(|x|{let (u,v)=x.split_once(':').ok_or("expected u:v")?;Ok::<_,&str>((u.parse().map_err(|_|"invalid vertex")?,v.parse().map_err(|_|"invalid vertex")?))}).collect::<Result<_,_>>()?;
            Ok((Graph::new(ws.len(),&es)?,ws))
        };
        let (g,ws)=match parse(){Ok(x)=>x,Err(e)=>{eprintln!("{e}");process::exit(2);}};
        let m=match weighted::minimum(&g,&ws){Ok(x)=>x,Err(e)=>{eprintln!("{e}");process::exit(2);}};
        let n=ws.iter().sum::<u64>();
        println!("n={n} min_half_edges={} selected={:?} witness_cost={} scaled={} threshold={} base_triangle={} counterexample_candidate={}",m.edges,m.selected,weighted::cost(&g,&m.selected),50*m.edges,n*n,g.triangle(),!g.triangle()&&50*m.edges>n*n);
        return;
    }
    let parse=|| -> Result<Graph,&'static str> {
        let n:usize=args.first().ok_or("usage: lemora-sparse-halves N [u:v ...]")?.parse().map_err(|_|"invalid n")?;
        let edges:Result<Vec<_>,_>=args.iter().skip(1).map(|e|{
            let (u,v)=e.split_once(':').ok_or("expected u:v")?;
            Ok::<_,&str>((u.parse().map_err(|_|"invalid vertex")?,v.parse().map_err(|_|"invalid vertex")?))
        }).collect();
        Graph::new(n,&edges?)
    };
    let g=match parse(){Ok(g)=>g,Err(e)=>{eprintln!("{e}");process::exit(2);}};
    let (m,s)=g.min_half();
    let subset:Vec<_>=(0..g.adj.len()).filter(|&v|s&(1<<v)!=0).collect();
    println!("n={} triangle={} min_half_edges={} subset={:?} scaled={} threshold={} counterexample={}",
        g.adj.len(),g.triangle(),m,subset,50*u64::from(m),(g.adj.len() as u64).pow(2),g.counterexample());
}

#[cfg(test)]
mod tests {
    use super::*;
    fn blowup_c5(k:usize)->Graph {
        let edges:Vec<_>=(0..5*k).flat_map(|u| (u+1..5*k).filter_map(move |v| {
            let d=(v/k)-(u/k);
            if d==1||d==4 {Some((u,v))}else{None}
        })).collect();
        Graph::new(5*k,&edges).unwrap()
    }
    #[test]
    fn balanced_c5_equality() {
        for k in [2,4] {
            let g=blowup_c5(k);
            assert!(!g.triangle());
            assert_eq!(g.min_half().0 as usize,k*k/2);
            assert!(!g.counterexample());
        }
        assert_eq!(blowup_c5(1).min_half().0,0);
    }
    #[test]
    fn complete_bipartite() {
        let edges:Vec<_>=(0..3).flat_map(|u|(3..8).map(move |v|(u,v))).collect();
        let g=Graph::new(8,&edges).unwrap();
        assert!(!g.triangle());
        assert_eq!(g.min_half().0,0);
        assert!(!g.counterexample());
    }
    #[test]
    fn reject_triangles() {
        let g=Graph::new(4,&[(0,1),(1,2),(0,2),(0,3),(1,3),(2,3)]).unwrap();
        assert!(g.triangle());
        assert!(50*g.min_half().0>16);
        assert!(!g.counterexample());
    }
    #[test]
    fn empty_and_invalid() {
        for n in [0,1,2] {assert!(!Graph::new(n,&[]).unwrap().counterexample());}
        for edges in [vec![(0,0)],vec![(0,2)],vec![(0,1),(1,0)]] {
            assert!(Graph::new(2,&edges).is_err());
        }
        assert!(Graph::new(21,&[]).is_err());
    }
    #[test]
    fn independent_oracle_all_graphs_on_five_vertices() {
        let n=5;
        let pairs:Vec<_>=(0..n).flat_map(|u|(u+1..n).map(move|v|(u,v))).collect();
        for bits in 0..(1usize<<pairs.len()) {
            let edges:Vec<_>=pairs.iter().enumerate().filter(|(i,_)|bits&(1<<i)!=0).map(|(_,e)|*e).collect();
            let g=Graph::new(n,&edges).unwrap();
            let has_triangle=(0..n).any(|a|(a+1..n).any(|b|(b+1..n).any(|c|
                edges.contains(&(a,b))&&edges.contains(&(a,c))&&edges.contains(&(b,c)))));
            assert_eq!(g.triangle(),has_triangle);
            // Independently enumerate 2-element subsets by pairs for odd n=5.
            let min=pairs.iter().map(|e|u32::from(edges.contains(e))).min().unwrap();
            assert_eq!(g.min_half().0,min);
        }
    }
    #[test]
    fn independent_oracle_on_six_vertices() {
        // Deterministic sample: all 64 cyclic edge masks plus fixed chords.
        for bits in 0..64u32 {
            let mut edges:Vec<_>=(0..6).filter(|&i|bits&(1<<i)!=0)
                .map(|i|if i==5{(0,5)}else{(i,i+1)}).collect();
            edges.extend([(0,3),(1,4)]);
            let g=Graph::new(6,&edges).unwrap();
            let mut best=u32::MAX;
            for a in 0..6 {for b in a+1..6 {for c in b+1..6 {
                let e=[(a,b),(a,c),(b,c)].iter().filter(|e|edges.contains(e)).count() as u32;
                best=best.min(e);
            }}}
            assert_eq!(g.min_half().0,best);
        }
    }
}
