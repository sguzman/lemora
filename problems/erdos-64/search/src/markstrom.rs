//! Fixed published graph6 controls, not a census.
use super::{Graph,Outcome};
fn decode(s:&str)->Graph{
    let bytes=s.as_bytes();
    let n=usize::from(bytes[0]-63);
    assert!(n>0&&n<=62);
    assert_eq!(bytes.len(),1+(n*(n-1)/2+5)/6);
    let mut es=vec![];
    let mut k=0;
    for j in 1..n{for i in 0..j{
        if (bytes[1+k/6]-63)&(1<<(5-k%6))!=0{es.push((i,j));}
        k+=1;
    }}
    Graph::new(n,&es).unwrap()
}
fn cycles_through(g:&Graph,len:usize)->(u64,Vec<u64>){
    fn visit(g:&Graph,root:usize,v:usize,seen:u64,depth:usize,len:usize,
             count:&mut u64,by:&mut[u64]){
        if depth==len{
            if g.adj[v]&(1<<root)!=0{
                *count+=1;
                for (i,x) in by.iter_mut().enumerate(){if seen&(1<<i)!=0{*x+=1;}}
            }
            return;
        }
        let mut next=g.adj[v]&!seen&(!0u64<<root);
        while next!=0{
            let u=next.trailing_zeros() as usize;
            next&=next-1;
            visit(g,root,u,seen|(1<<u),depth+1,len,count,by);
        }
    }
    let mut count=0;
    let mut by=vec![0;g.adj.len()];
    for r in 0..g.adj.len(){visit(g,r,r,1<<r,1,len,&mut count,&mut by);}
    assert_eq!(count%2,0);
    assert!(by.iter().all(|x|x%2==0));
    (count/2,by.into_iter().map(|x|x/2).collect())
}
#[test]
fn markstrom_vertex_deletion_obstruction(){
    let lines=include_str!("../data/markstrom24.g6").lines();
    let mut n=0;
    for (line,(expected,min,max)) in lines.zip([(330,195,256),(315,184,232),(207,123,158),(228,135,185)]){
        let g=decode(line);
        assert_eq!(g.adj.len(),24);
        assert!(g.adj.iter().all(|a|a.count_ones()==3));
        assert_eq!(cycles_through(&g,4).0,0);
        assert_eq!(cycles_through(&g,8).0,0);
        let (total,by)=cycles_through(&g,16);
        assert_eq!(total,expected);
        assert_eq!(by.iter().min(),Some(&min));
        assert_eq!(by.iter().max(),Some(&max));
        assert!(by.iter().all(|&x|x<total));
        for removed in 0..24{
            let mut es=vec![];
            for i in 0..24{for j in i+1..24{
                if i!=removed&&j!=removed&&g.adj[i]&(1<<j)!=0{
                    es.push((i-usize::from(i>removed),j-usize::from(j>removed)));
                }
            }}
            let h=Graph::new(23,&es).unwrap();
            let Outcome::Found(p)=h.search(10_000_000) else {panic!("16-cycle missing");};
            assert_eq!(p.len(),16);assert!(h.validates(&p));
        }
        n+=1;
    }
    assert_eq!(n,4);
    assert_eq!(include_str!("../data/markstrom24.g6").lines().count(),4);
}

#[test]
fn markstrom_edge_deletion_obstruction(){
    let mut count=0;
    for (data,n,expected) in [
        (include_str!("../data/markstrom24.g6"),24,4),
        (include_str!("../data/markstrom26.g6"),26,23),
    ]{
        assert_eq!(data.lines().count(),expected);
        for line in data.lines(){
            let g=decode(line);
            assert_eq!(g.adj.len(),n);
            assert!(g.adj.iter().all(|a|a.count_ones()==3));
            assert_eq!(cycles_through(&g,4).0,0);
            assert_eq!(cycles_through(&g,8).0,0);
            let es:Vec<_>=(0..n).flat_map(|i|(i+1..n).filter_map({
                let g=&g;
                move |j| (g.adj[i]&(1<<j)!=0).then_some((i,j))
            })).collect();
            for removed in 0..es.len(){
                let keep:Vec<_>=es.iter().enumerate().filter_map(|(i,&e)|(i!=removed).then_some(e)).collect();
                let h=Graph::new(n,&keep).unwrap();
                let Outcome::Found(p)=h.search(10_000_000) else {panic!("no surviving cycle witness");};
                assert_eq!(p.len(),16);
                assert!(h.validates(&p));
                count+=1;
            }
        }
    }
    assert_eq!(count,1041);
}
