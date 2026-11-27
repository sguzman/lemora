//! Restricted heavy-side witness patterns with independent exceptional support.
use super::{Graph,weighted};

struct Pattern { ordinary:u64, edges:u64, order:Vec<(usize,u64)> }
fn patterns(g:&Graph,exception:[usize;3])->Vec<Pattern>{
    let ex=exception.iter().fold(0u64,|m,&i|m|(1<<i));
    let mut result=vec![];
    for ordinary in 0..1024u64{
        if ordinary&ex!=0{continue;}
        for mask in 0..8u64{
            let selected:Vec<_>=(0..3).filter(|&i|mask&(1<<i)!=0).collect();
            if selected.iter().enumerate().any(|(i,&a)|selected[..i].iter().any(|&b|g.adj[exception[a]]&(1<<exception[b])!=0)){continue;}
            let mut order:Vec<_>=selected.iter().map(|&i|(i,u64::from((g.adj[exception[i]]&ordinary).count_ones()))).collect();
            order.sort_by_key(|&(_,d)|d);
            result.push(Pattern{ordinary,edges:u64::from(g.count(ordinary)),order});
        }
    }
    result
}
fn witness(ps:&[Pattern],exception:[usize;3],a:u64,b:[u64;3])->Option<Vec<u64>>{
    let n=7*a+b.iter().sum::<u64>();
    let k=n/2;
    for p in ps{
        let r=u64::from(p.ordinary.count_ones())*a;
        if r>k{continue;}
        let mut left=k-r;
        let mut cost=p.edges*a*a;
        let mut x:Vec<u64>=(0..10).map(|i|if p.ordinary&(1<<i)!=0{a}else{0}).collect();
        for &(i,d) in &p.order{
            let z=left.min(b[i]);
            x[exception[i]]=z;
            left-=z;
            cost+=a*d*z;
        }
        if left==0&&50*cost<=n*n{return Some(x);}
    }
    None
}
#[test]
fn heavy_grid_coverage(){
    let v:Vec<u32>=(0..32u32).filter(|x|x.count_ones()==2).collect();
    let mut es=vec![];
    for i in 0..10{for j in i+1..10{if v[i]&v[j]==0{es.push((i,j));}}}
    let g=Graph::new(10,&es).unwrap();
    let types=[[0,1,2],[0,1,3],[0,1,4],[0,1,9]];
    let mut covered=vec![];
    let mut fallback=0;
    for ex in types{
        let ps=patterns(&g,ex);
        let mut yes=0;
        for b in 0..=12{for c in 0..=12{for d in 0..=12{
            if b+c+d<=6{continue;}
            let n=14+b+c+d;
            let mut w=vec![2;10];
            for (i,z) in ex.into_iter().zip([b,c,d]){w[i]=z;}
            if let Some(x)=witness(&ps,ex,2,[b,c,d]){
                yes+=1;
                assert_eq!(x.iter().sum::<u64>(),n/2);
                assert!(x.iter().zip(&w).all(|(x,w)|x<=w));
                assert!(50*weighted::cost(&g,&x)<=n*n);
            }else{
                // A failure of the restricted pattern class is NOT a counterexample.
                assert!(50*weighted::minimum(&g,&w).unwrap().edges<=n*n);
                fallback+=1;
            }
        }}}
        covered.push(yes);
    }
    println!("covered={covered:?} fallback={fallback}");
    assert_eq!(covered,vec![2113,2113,2113,2113]);
    assert_eq!(fallback,0);
}

#[test]
fn very_heavy_fractional_witness(){
    let v:Vec<u32>=(0..32u32).filter(|x|x.count_ones()==2).collect();
    let mut es=vec![];
    for i in 0..10{for j in i+1..10{if v[i]&v[j]==0{es.push((i,j));}}}
    let g=Graph::new(10,&es).unwrap();
    let mut checked=0;
    for i in 0..10{for j in i+1..10{for k in j+1..10{
        let ex=[i,j,k];
        for a in 0..=2u64{for b in 0..=60u64{for c in [0,7,26,60]{
            let d=60;
            let total=b+c+d;
            if total<26*a{continue;}
            let weights=[b,c,d];
            // Doubled weights: ordinary half mass a; exceptional total selected B.
            let mut x=vec![a;10];
            for &i in &ex{x[i]=0;}
            let mut best=(0,0);
            for mask in 0..8u64{
                let indices:Vec<_>=(0..3).filter(|&i|mask&(1<<i)!=0).collect();
                if indices.iter().enumerate().any(|(i,&p)|indices[..i].iter().any(|&q|g.adj[ex[p]]&(1<<ex[q])!=0)){continue;}
                let mass:u64=indices.iter().map(|&i|2*weights[i]).sum();
                if mass>best.0{best=(mass,mask);}
            }
            assert!(best.0>=total);
            let mut left=total;
            for i in 0..3{if best.1&(1<<i)!=0{let z=left.min(2*weights[i]);x[ex[i]]=z;left-=z;}}
            assert_eq!(left,0);
            let n=7*a+total;
            assert_eq!(x.iter().sum::<u64>(),n);
            assert!(50*weighted::cost(&g,&x)<=4*n*n);
            checked+=1;
        }}}
    }}}
    assert!(checked>0);
}

/* Coordinates (x,y,z)=(b,b+c,B), with a=1.
   All calculations use doubled selected masses and integer endpoints.
   A single pattern at all four vertices extends by interpolation:
   ordinary parts are fixed, exceptional support is independent,
   and edge cost is affine in exceptional selected mass. */
fn tangent_pass(p:&Pattern,v:[u64;3])->bool{
    let [x,y,z]=v;
    let b=[x,y-x,z-y];
    let full=2*u64::from(p.ordinary.count_ones());
    if full>7+z{return false;}
    let mut rem=7+z-full;
    let mut cost=2*p.edges;
    for &(i,d) in &p.order{
        let q=rem.min(2*b[i]);
        rem-=q;cost+=d*q;
    }
    rem==0&&5*cost<=4*z+8
}
#[test]
fn continuous_tetrahedron_audit(){
    use std::collections::HashMap;
    let v:Vec<u32>=(0..32u32).filter(|x|x.count_ones()==2).collect();
    let mut es=vec![];
    for i in 0..10{for j in i+1..10{if v[i]&v[j]==0{es.push((i,j));}}}
    let g=Graph::new(10,&es).unwrap();
    let perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
    let mut failures=vec![];
    let mut mixed_failures=vec![];
    let mut refined_failures=vec![];
    let mut refined_leaves=vec![];
    let mut unresolved_leaves=vec![];
    for ex in [[0,1,2],[0,1,3],[0,1,4],[0,1,9]]{
        let ps=patterns(&g,ex);
        let mut cache:HashMap<[u64;3],Vec<u64>>=HashMap::new();
        let mut count=0;let mut bad=0;let mut mixed_bad=0;
        let mut refined_bad=0;let mut leaves=0;let mut gaps=0;
        let mut refined_cache=HashMap::new();
        for z in 3..26{for y in 0..=z{for x in 0..=y{for p in perms{
            let mut vs=[[x,y,z];4];
            for j in 0..3{vs[j+1]=vs[j];vs[j+1][p[j]]+=1;}
            if vs.iter().any(|v|v[0]>v[1]||v[1]>v[2]){continue;}
            count+=1;
            for &v in &vs{cache.entry(v).or_insert_with(||{
                let mut bits=vec![0u64;ps.len().div_ceil(64)];
                for (i,p) in ps.iter().enumerate(){if tangent_pass(p,v){bits[i/64]|=1<<(i%64);}}
                bits
            });}
            let b=vs.map(|v|&cache[&v]);
            if !(0..b[0].len()).any(|i|b[0][i]&b[1][i]&b[2][i]&b[3][i]!=0){
                bad+=1;
                let cs=vs.map(|v|corners(&g,ex,v,1));
                if !choose(&g,&cs){
                    mixed_bad+=1;
                    let scaled=vs.map(|v|v.map(|x|64*x));
                    let (ok,bad)=refine(&g,ex,scaled,0,&mut refined_cache);
                    leaves+=ok;gaps+=bad;
                    if bad!=0{refined_bad+=1;println!("residual parent {ex:?} {vs:?}: {bad} leaves");}
                }
            }
        }}}}
        assert_eq!(count,17549);
        failures.push(bad);
        mixed_failures.push(mixed_bad);
        refined_failures.push(refined_bad);
        refined_leaves.push(leaves);
        unresolved_leaves.push(gaps);
    }
    println!("uncertified initial tetrahedra: {failures:?}");
    assert_eq!(failures,vec![2,2,6,19]);
    assert_eq!(mixed_failures,vec![1,0,6,8]);
    assert_eq!(refined_failures,vec![1,0,2,3]);
    assert_eq!(refined_leaves,vec![6,0,61,77]);
    assert_eq!(unresolved_leaves,vec![1,0,11,16]);
}

#[derive(Clone,Debug)]
struct Corner { x:Vec<u64>, q:u64, n:u64 }

// Coordinates scaled by a common denominator D. Capacities and half
// masses are represented at twice that scale. Enumerate all endpoint
// vertices of the feasible capped simplex by the exchange reduction.
fn corners(g:&Graph,ex:[usize;3],v:[u64;3],d:u64)->Vec<Corner>{
    let [x,y,z]=v;
    let mut w=vec![2*d;10];
    for (i,b) in ex.into_iter().zip([x,y-x,z-y]){w[i]=2*b;}
    let k=7*d+z;
    let n=2*k;
    let mut out=vec![];
    let mut seen=std::collections::BTreeSet::new();
    let mut add=|x:&Vec<u64>|{
        let q=weighted::cost(g,x);
        if 50*q<=n*n&&seen.insert(x.clone()){out.push(Corner{x:x.clone(),q,n});}
    };
    for m in 0..1024u64{
        let mut x:Vec<u64>=(0..10).map(|i|if m&(1<<i)!=0{w[i]}else{0}).collect();
        let used=x.iter().sum::<u64>();
        if used>k{continue;}
        let rem=k-used;
        if rem==0{add(&x);continue;}
        for i in 0..10{
            if m&(1<<i)==0&&rem<=w[i]{
                x[i]=rem;add(&x);x[i]=0;
            }
        }
    }
    out.sort_by_key(|c|c.q);
    out
}
fn pair_ok(g:&Graph,a:&Corner,b:&Corner)->bool{
    let mut cross=0u64;
    for i in 0..10{for j in 0..i{
        if g.adj[i]&(1<<j)!=0{cross+=a.x[i]*b.x[j]+a.x[j]*b.x[i];}
    }}
    50*cross<=2*a.n*b.n
}
fn choose(g:&Graph,cs:&[Vec<Corner>;4])->bool{
    fn search(g:&Graph,cs:&[Vec<Corner>;4],order:&[usize;4],
              sel:&mut Vec<(usize,usize)>)->bool{
        if sel.len()==4{return true;}
        let i=order[sel.len()];
        for (j,c) in cs[i].iter().enumerate(){
            if sel.iter().all(|&(a,b)|pair_ok(g,c,&cs[a][b])){
                sel.push((i,j));
                if search(g,cs,order,sel){return true;}
                sel.pop();
            }
        }
        false
    }
    let mut order=[0,1,2,3];
    order.sort_by_key(|&i|cs[i].len());
    search(g,cs,&order,&mut vec![])
}

/* Longest-edge bisection, depth <=6, all coordinates on denominator 64.
   Each pair of children has disjoint interiors and covers its parent.
   Return counts of certified and unresolved leaves. No unresolved leaf
   is silently treated as certified. */
fn refine(g:&Graph,ex:[usize;3],vs:[[u64;3];4],depth:usize,
          cache:&mut std::collections::HashMap<[u64;3],Vec<Corner>>)->(usize,usize){
    for &v in &vs{cache.entry(v).or_insert_with(||corners(g,ex,v,64));}
    let cs=vs.map(|v|cache[&v].clone());
    if choose(g,&cs){return (1,0);}
    if depth==6{return (0,1);}
    let mut pair=(0,1);
    let mut best=0;
    for i in 0..4{for j in 0..i{
        let d:u64=(0..3).map(|k|vs[i][k].abs_diff(vs[j][k]).pow(2)).sum();
        if d>best{best=d;pair=(j,i);}
    }}
    let (i,j)=pair;
    let mut mid=[0;3];
    for k in 0..3{
        let sum=vs[i][k]+vs[j][k];
        assert_eq!(sum%2,0);
        mid[k]=sum/2;
    }
    let mut a=vs;let mut b=vs;
    a[i]=mid;b[j]=mid;
    let (l1,g1)=refine(g,ex,a,depth+1,cache);
    let (l2,g2)=refine(g,ex,b,depth+1,cache);
    (l1+l2,g1+g2)
}
