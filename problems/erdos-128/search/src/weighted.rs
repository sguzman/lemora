use super::Graph;

#[derive(Debug, PartialEq, Eq)]
pub struct Minimum {
    pub edges: u64,
    pub selected: Vec<u64>,
}

// No materialized blow-up. The exchange argument shows that a minimum
// exists with at most one part neither empty nor full.
pub fn minimum(g: &Graph, weights: &[u64]) -> Result<Minimum, &'static str> {
    let h=g.adj.len();
    if weights.len()!=h || h>20 || weights.iter().any(|&w| w>1_000_000) {
        return Err("weighted instance outside budget");
    }
    let target=weights.iter().sum::<u64>()/2;
    let mut best=Minimum{edges:u64::MAX,selected:vec![]};
    for mask in 0..(1u64<<h) {
        let mut size=0;
        let mut edges=0;
        let mut full=vec![0;h];
        for i in 0..h {
            if mask&(1<<i)==0 {continue;}
            size+=weights[i];
            full[i]=weights[i];
            for j in 0..i {
                if g.adj[i]&(1<<j)!=0 && mask&(1<<j)!=0 {edges+=weights[i]*weights[j];}
            }
        }
        if size>target || edges>=best.edges {continue;}
        let remainder=target-size;
        if remainder==0 {
            best=Minimum{edges,selected:full};
            continue;
        }
        for i in 0..h {
            if mask&(1<<i)!=0 || remainder>weights[i] {continue;}
            let neighbors=(0..h).filter(|&j|g.adj[i]&(1<<j)!=0).map(|j|full[j]).sum::<u64>();
            let cost=edges+remainder*neighbors;
            if cost<best.edges {
                let mut selected=full.clone(); selected[i]=remainder;
                best=Minimum{edges:cost,selected};
            }
        }
    }
    if best.edges==u64::MAX {return Err("no feasible half");}
    Ok(best)
}

pub fn cost(g:&Graph, x:&[u64])->u64 {
    let mut e=0;
    for i in 0..x.len() {for j in 0..i {
        if g.adj[i]&(1<<j)!=0 {e+=x[i]*x[j];}
    }}
    e
}

#[cfg(test)]
mod tests {
    use super::*;
    fn c5()->Graph{Graph::new(5,&[(0,1),(1,2),(2,3),(3,4),(0,4)]).unwrap()}
    fn check(g:&Graph,w:&[u64]) {
        let result=minimum(g,w).unwrap();
        assert_eq!(result.selected.iter().sum::<u64>(),w.iter().sum::<u64>()/2);
        assert!(result.selected.iter().zip(w).all(|(x,y)|x<=y));
        assert_eq!(cost(g,&result.selected),result.edges);
        let parts:Vec<_>=w.iter().enumerate().flat_map(|(i,&w)|std::iter::repeat(i).take(w as usize)).collect();
        let mut edges=vec![];
        for i in 0..parts.len(){for j in i+1..parts.len(){
            if g.adj[parts[i]]&(1<<parts[j])!=0{edges.push((i,j));}
        }}
        let expanded=Graph::new(parts.len(),&edges).unwrap();
        assert_eq!(u64::from(expanded.min_half().0),result.edges);
    }
    #[test]
    fn weighted_cycle_vs_expanded() {
        for a in 0..=3 {for b in 0..=3 {for c in 0..=3 {
            check(&c5(),&[a,b,c,2,1]);
        }}}
    }
    #[test]
    fn all_base_graphs_on_four_vertices() {
        let pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
        for mask in 0..64 {
            let es:Vec<_>=pairs.iter().enumerate().filter(|(i,_)|mask&(1<<i)!=0).map(|(_,e)|*e).collect();
            let g=Graph::new(4,&es).unwrap();
            for w in [[1,2,3,1],[0,1,0,3],[2,2,2,2]] {check(&g,&w);}
        }
    }
    #[test]
    fn large_equality_controls() {
        let k=1_000_000;
        assert_eq!(minimum(&c5(),&[k;5]).unwrap().edges,k*k/2);
        // Petersen: vertices are 2-subsets of a 5-set; adjacency = disjointness.
        let v:Vec<u32>=(0u32..32).filter(|x|x.count_ones()==2).collect();
        let mut edges=vec![];
        for i in 0..v.len(){for j in i+1..v.len(){if v[i]&v[j]==0{edges.push((i,j));}}}
        let g=Graph::new(10,&edges).unwrap();
        assert!(!g.triangle());
        assert_eq!(minimum(&g,&[k;10]).unwrap().edges,2*k*k);
        check(&g,&[1;10]);
    }
    #[test]
    fn invalid_weights() {
        assert!(minimum(&c5(),&[1,2]).is_err());
        assert!(minimum(&c5(),&[1_000_001;5]).is_err());
        assert_eq!(minimum(&c5(),&[0;5]).unwrap().edges,0);
    }
}
