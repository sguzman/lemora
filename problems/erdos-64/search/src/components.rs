//! Degree-three criticality on the component incidence quotient.
use super::Graph;
fn low_components(g:&Graph)->Vec<u64>{
    let mut remaining=0;
    for (i,a) in g.adj.iter().enumerate(){if a.count_ones()==3{remaining|=1u64<<i;}}
    let mut components=vec![];
    while remaining!=0{
        let mut todo=1u64<<remaining.trailing_zeros();
        let mut c=0;
        while todo!=0{
            let i=todo.trailing_zeros() as usize;
            let bit=1u64<<i;
            todo&=!bit;
            if remaining&bit==0{continue;}
            remaining&=!bit;c|=bit;
            todo|=g.adj[i]&remaining;
        }
        components.push(c);
    }
    components
}
fn quotient(g:&Graph)->Vec<Vec<u32>>{
    let c=low_components(g);
    g.adj.iter().filter(|a|a.count_ones()>3)
        .map(|a|c.iter().map(|&x|(a&x).count_ones()).collect()).collect()
}
// Preconditions: min degree >=3, high vertices independent, L nonempty.
fn quotient_critical(c:usize,rows:&[Vec<u32>])->bool{
    assert!(c>0&&c<64);
    for mask in 1..(1u64<<c)-1{
        if !rows.iter().any(|r|{
            let d:u32=r.iter().enumerate().filter(|(i,_)|mask&(1<<i)!=0).map(|(_,v)|v).sum();
            d==1||d==2
        }){return false;}
    }
    true
}
fn direct_critical(g:&Graph)->bool{
    let n=g.adj.len();
    for mask in 1..(1u64<<n)-1{
        if (0..n).all(|v|mask&(1<<v)==0||(g.adj[v]&mask).count_ones()>=3){return false;}
    }
    // Under high independence every edge has a degree-three end,
    // so an edge-proper spanning subgraph cannot have minimum degree 3.
    true
}
#[test]
fn quotient_criticality_exhaustive_controls(){
    let mut checked=0;
    for n in 4..=6{
        let es:Vec<_>=(0..n).flat_map(|i|(i+1..n).map(move|j|(i,j))).collect();
        for mask in 0..(1u64<<es.len()){
            let edges:Vec<_>=es.iter().enumerate().filter_map(|(i,&e)|(mask&(1<<i)!=0).then_some(e)).collect();
            let g=Graph::new(n,&edges).unwrap();
            if g.min_degree()<3{continue;}
            if edges.iter().any(|&(i,j)|g.adj[i].count_ones()>3&&g.adj[j].count_ones()>3){continue;}
            let c=low_components(&g).len();
            let rows=quotient(&g);
            let actual=quotient_critical(c,&rows);
            assert_eq!(actual,direct_critical(&g));
            assert_eq!(actual,quotient_critical_peel(c,&rows));
            if actual&&c>=2{
                let split=rows.iter().filter(|r|r.iter().filter(|&&x|x==2).count()==2&&r.iter().sum::<u32>()==4).count();
                assert!(c<=rows.len()+split);
            }
            checked+=1;
        }
    }
    assert!(checked>100);
}
#[test]
fn quotient_split_controls(){
    // Two components: one degree-four high vertex with two neighbors each.
    assert!(quotient_critical(2,&[vec![2,2]]));
    assert!(!quotient_critical(2,&[vec![3,3]]));
    // Every singleton has a light incidence, yet the union of the first two
    // components has none. Singleton tests alone are insufficient.
    assert!(!quotient_critical(3,&[vec![2,2,1],vec![1,2,1]]));
}

/* Delete one low component, then repeatedly peel every high vertex
   of positive remaining degree below 3 together with all its remaining
   adjacent low components. Zero-degree high vertices are irrelevant.
   Returns the surviving index mask, a maximal qualifying core. */
fn quotient_peel(c:usize,rows:&[Vec<u32>],seed:usize)->u64{
    assert!(c>0&&c<64&&seed<c);
    let mut live=((1u64<<c)-1)&!(1<<seed);
    loop{
        let mut remove=0;
        for r in rows{
            let mut neighbors=0;
            let mut degree=0;
            for (i,&w) in r.iter().enumerate(){
                if live&(1<<i)!=0&&w!=0{neighbors|=1<<i;degree+=w;}
            }
            if degree<3{remove|=neighbors;}
        }
        if remove==0{return live;}
        live&=!remove;
    }
}
fn quotient_critical_peel(c:usize,rows:&[Vec<u32>])->bool{
    (0..c).all(|i|quotient_peel(c,rows,i)==0)
}
#[test]
fn quotient_peel_exhaustive(){
    // All pairs of three-column rows with entries 0..3 and row sum >=4.
    let rows:Vec<Vec<u32>>=(0..64u32).map(|x|vec![x%4,(x/4)%4,(x/16)%4])
        .filter(|r|r.iter().sum::<u32>()>=4).collect();
    for a in &rows{for b in &rows{
        let rs=[a.clone(),b.clone()];
        assert_eq!(quotient_critical(3,&rs),quotient_critical_peel(3,&rs));
    }}
}
#[test]
fn c4_component_neighbor_capacity(){
    // K5 incidence subdivision, with disjoint original edges matched.
    // A C4-free min-degree-three control, not a dyadic-free candidate.
    let pairs=[[(0,1),(2,3)],[(0,2),(3,4)],[(0,3),(1,4)],
               [(0,4),(1,2)],[(1,3),(2,4)]];
    let mut es=vec![];
    for (i,p) in pairs.iter().enumerate(){
        let x=5+2*i;
        for (j,&(u,v)) in p.iter().enumerate(){es.extend([(u,x+j),(v,x+j)]);}
        es.push((x,x+1));
    }
    let g=Graph::new(15,&es).unwrap();
    assert_eq!(g.min_degree(),3);
    for i in 0..15{for j in i+1..15{
        assert!((g.adj[i]&g.adj[j]).count_ones()<=1);
    }}
    for component in low_components(&g){
        for h in 0..5{
            let neighbors=g.adj[h]&component;
            let demand:u32=(0..15).filter(|&v|neighbors&(1<<v)!=0)
                .map(|v|(g.adj[v]&component).count_ones()).sum();
            assert!(demand<=component.count_ones());
        }
    }
    assert_eq!(quotient_critical(5,&quotient(&g)),quotient_critical_peel(5,&quotient(&g)));
}
