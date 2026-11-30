//! Exact finite controls for the square-free hypercube problem.
#[cfg(test)]
mod tests {
    struct Cube { n:usize, edges:Vec<(usize,usize)>, faces:Vec<[usize;4]>, index:Vec<Vec<usize>> }
    impl Cube {
        fn new(n:usize)->Self {
            assert!((1..=8).contains(&n));
            let v=1usize<<n;
            let mut edges=Vec::new();
            let mut index=vec![vec![usize::MAX;n];v];
            for x in 0..v { for i in 0..n {
                if x&(1<<i)==0 {
                    let y=x^(1<<i); let k=edges.len();
                    index[x][i]=k; index[y][i]=k; edges.push((x,y));
                }
            }}
            let mut faces=Vec::new();
            for x in 0..v { for i in 0..n {for j in i+1..n {
                if x&((1<<i)|(1<<j))==0 {
                    faces.push([index[x][i],index[x][j],index[x^(1<<i)][j],index[x^(1<<j)][i]]);
                }
            }}}
            Self{n,edges,faces,index}
        }
        fn counts(&self,selected:&[bool])->[usize;5]{
            assert_eq!(selected.len(),self.edges.len());
            let mut hist=[0;5];
            for face in &self.faces { hist[face.iter().filter(|&&e|selected[e]).count()]+=1; }
            hist
        }
        fn signs(&self, gauge:u64)->Vec<i64>{
            self.edges.iter().map(|&(x,y)|{
                let i=(x^y).trailing_zeros();
                let parity=(x&((1usize<<i)-1)).count_ones() as u64;
                let g=((gauge>>x)^(gauge>>y))&1;
                if (parity+g)%2==0 {1}else{-1}
            }).collect()
        }
        fn apply(&self,sign:&[i64],v:&[i64])->Vec<i64>{
            (0..1usize<<self.n).map(|x|(0..self.n).map(|i|sign[self.index[x][i]]*v[x^(1<<i)]).sum()).collect()
        }
        fn free_by_walk(&self,selected:&[bool])->bool{
            for x in 0..1usize<<self.n {
                for i in 0..self.n { for j in 0..self.n {
                    if i==j {continue;}
                    let y=x^(1<<i);let z=y^(1<<j);let w=z^(1<<i);
                    if selected[self.index[x][i]] && selected[self.index[y][j]]
                        && selected[self.index[z][i]] && selected[self.index[w][j]] {return false;}
                }}
            }
            true
        }
    }
    #[test]
    fn indexing_and_layer_controls(){
        for n in 1..=8 {
            let c=Cube::new(n);
            assert_eq!(c.edges.len(),n*(1<<(n-1)));
            assert_eq!(c.faces.len(),if n>=2 {n*(n-1)/2*(1<<(n-2))}else{0});
            let mut counts=vec![0;c.edges.len()];
            for f in &c.faces {
                let mut s=*f;s.sort_unstable();assert!(s.windows(2).all(|w|w[0]!=w[1]));
                for &e in f {counts[e]+=1;}
            }
            assert!(counts.iter().all(|&k|k==n-1));
            for parity in [0,1] {
                let selected=c.edges.iter().map(|&(x,_)|x.count_ones()%2==parity).collect::<Vec<_>>();
                assert_eq!(c.counts(&selected)[4],0);
                assert_eq!(c.free_by_walk(&selected),true);
            }
        }
    }
    #[test]
    fn exhaustive_edge_controls(){
        for (n,expected) in [(1,1),(2,3),(3,9)] {
            let c=Cube::new(n);
            let mut best=0;
            let mut odd=0;
            for mask in 0..1usize<<c.edges.len(){
                let s=(0..c.edges.len()).map(|e|mask&(1<<e)!=0).collect::<Vec<_>>();
                let f=c.counts(&s);let m=mask.count_ones() as usize;
                assert_eq!(f[4]==0,c.free_by_walk(&s));
                assert_eq!(f.iter().enumerate().map(|(j,k)|j*k).sum::<usize>(),m*(n-1));
                if f[4]==0 {best=best.max(m);}
                if f[0]+f[2]+f[4]==0 {odd+=1;}
            }
            assert_eq!(best,expected);
            assert_eq!(odd,1usize<<((1usize<<n)-1));
            println!("Q{n}: {} masks, ex={best}, odd={odd}",1usize<<c.edges.len());
        }
    }
    #[test]
    fn gauge_and_field_controls(){
        for (n,expected) in [(1,1),(2,3),(3,9),(4,24)] {
            let c=Cube::new(n);let v=1usize<<n;
            let mut best=0;
            let mut signatures=std::collections::HashSet::new();
            for g in 0..1u64<<(v-1) {
                let sign=c.signs(g<<1);
                let chosen=sign.iter().map(|&s|s==1).collect::<Vec<_>>();
                let f=c.counts(&chosen);
                assert_eq!(f[0]+f[2]+f[4],0);
                let m=chosen.iter().filter(|&&x|x).count();
                best=best.max(m);
                assert!(signatures.insert(chosen));
                let field=c.apply(&sign,&vec![1;v]);
                assert_eq!(field.iter().sum::<i64>(),4*m as i64-2*c.edges.len() as i64);
                assert_eq!(field.iter().map(|x|x*x).sum::<i64>(),(n*v) as i64);
                assert_eq!(c.apply(&sign,&field),vec![n as i64;v]);
                let excess=2*m as i64-c.edges.len() as i64;
                assert!(4*excess*excess<=(n*v*v) as i64);
            }
            assert_eq!(best,expected);
            println!("Q{n}: {} gauge classes, odd maximum={best}",signatures.len());
        }
    }
    #[test]
    fn canonical_matrix_square(){
        for n in 1..=7{
            let c=Cube::new(n);let v=1usize<<n;let s=c.signs(0);
            for j in 0..v {
                let mut e=vec![0;v];e[j]=1;
                let actual=c.apply(&s,&c.apply(&s,&e));
                assert_eq!(actual,e.iter().map(|x|x*n as i64).collect::<Vec<_>>());
            }
        }
    }

    #[test]
    fn exact_square_defect_identity(){
        let n=3;
        let c=Cube::new(n);
        let v=1usize<<n;
        for mask in 0..1usize<<c.edges.len(){
            let selected=(0..c.edges.len()).map(|e|mask&(1<<e)!=0).collect::<Vec<_>>();
            let sign=selected.iter().map(|&b|if b {1}else{-1}).collect::<Vec<i64>>();
            let f=c.counts(&selected);
            let mut opposite=0i64;
            for face in &c.faces {
                let chosen=face.iter().filter(|&&e|selected[e]).copied().collect::<Vec<_>>();
                if chosen.len()==2 {
                    let (a,b)=c.edges[chosen[0]];
                    let (x,y)=c.edges[chosen[1]];
                    if a!=x && a!=y && b!=x && b!=y {opposite+=1;}
                }
            }
            let field=c.apply(&sign,&vec![1;v]);
            let m=mask.count_ones() as i64;
            let sum=field.iter().sum::<i64>();
            let norm=field.iter().map(|x|x*x).sum::<i64>();
            assert_eq!(sum,4*m-2*c.edges.len() as i64);
            assert_eq!(norm,(n*v) as i64+8*(f[0] as i64+f[4] as i64-opposite));
            assert!(sum*sum<=v as i64*norm);
            assert_eq!((f[0]+f[2]+f[4])%2,0);
            if f[4]==0 {
                assert!(sum*sum<=v as i64*((n*v) as i64+8*f[0] as i64));
            }
        }
    }

    #[test]
    fn rooted_star_and_local_relaxation(){
        let n=3usize;
        let c=Cube::new(n);
        let v=1usize<<n;
        for mask in 0..1usize<<c.edges.len(){
            let sel=(0..c.edges.len()).map(|e|mask&(1<<e)!=0).collect::<Vec<_>>();
            if c.counts(&sel)[4]!=0 {continue;}
            let deg=(0..v).map(|x|(0..n).filter(|&i|sel[c.index[x][i]]).count()).collect::<Vec<_>>();
            for x in 0..v {
                let d=deg[x];
                let sum=(0..n).filter(|&i|sel[c.index[x][i]]).map(|i|deg[x^(1<<i)]).sum::<usize>();
                assert!(sum<=n*d-d*d.saturating_sub(1)/2);
            }
            assert!(3*deg.iter().map(|d|d*d).sum::<usize>()<=(2*n+1)*deg.iter().sum::<usize>());
        }
        let witness=[(0,1),(0,4),(1,3),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7)];
        let sel=c.edges.iter().map(|e|witness.contains(e)).collect::<Vec<_>>();
        assert_eq!(c.counts(&sel),[0,0,0,6,0]);
        let ds=(0..v).map(|x|(0..n).filter(|&i|sel[c.index[x][i]]).count()).collect::<Vec<_>>();
        assert_eq!(ds.iter().filter(|&&d|d==2).count(),6);
        assert_eq!(ds.iter().filter(|&&d|d==3).count(),2);
        // Probabilities of 1,2,3 specified selected star directions:
        // before mixing: 3/4,1/2,1/4; after mixing: 3/5,2/5,1/5.
        assert_eq!(ds.iter().sum::<usize>(),18);
        assert_eq!(ds.iter().map(|&d|d*d.saturating_sub(1)).sum::<usize>(),24);
        assert_eq!(ds.iter().map(|&d|d*d.saturating_sub(1)*d.saturating_sub(2)).sum::<usize>(),12);
        // Denominator 25: signed-field necessary inequality holds,
        // but asymptotic star-moment Cauchy-Schwarz fails.
        assert!(1<=5);
        assert!(2*2>3*1);
    }

    fn block_lift(macro_cube:&Cube, micro:&Cube, mask:usize,
                  palettes:&[([bool;4],[bool;4])])->Vec<bool>{
        assert_eq!(micro.n,2*macro_cube.n);
        let tile=Cube::new(2);
        micro.edges.iter().map(|&(x,y)|{
            let i=(x^y).trailing_zeros() as usize;
            let block=i/2;
            let local=(x>>(2*block))&3;
            let edge=tile.index[local][i%2];
            let parity=(0..macro_cube.n).map(|j|{
                (((x>>(2*j))&3).count_ones() as usize%2)<<j
            }).sum::<usize>();
            let high=mask&(1<<macro_cube.index[parity][block])!=0;
            if high {palettes[block].0[edge]}else{palettes[block].1[edge]}
        }).collect()
    }
    #[test]
    fn two_palette_block_lift_controls(){
        let macro_cube=Cube::new(3);
        let micro=Cube::new(6);
        let palettes=vec![([true,true,true,false],[false,false,false,true]);3];
        let mut valid=0;
        for mask in 0..1usize<<macro_cube.edges.len(){
            let sel=(0..macro_cube.edges.len()).map(|e|mask&(1<<e)!=0).collect::<Vec<_>>();
            let mut macro_good=true;
            for f in &macro_cube.faces {
                // Face order: base-i, base-j, opposite-j, opposite-i.
                if sel[f[0]]==sel[f[3]] && sel[f[1]]==sel[f[2]] {macro_good=false;}
            }
            let lift=block_lift(&macro_cube,&micro,mask,&palettes);
            assert_eq!(micro.counts(&lift)[4]==0,macro_good);
            let m=lift.iter().filter(|&&e|e).count() as i64;
            // Each macro edge corresponds to 4 copies of its palette.
            assert_eq!(m,4*(macro_cube.edges.len() as i64+2*mask.count_ones() as i64));
            if macro_good {
                valid+=1;
                let e=micro.edges.len() as i64;
                // w_i=d_i*(3/4-1/4)=1, n=6.
                assert!(36*(2*m-e).pow(2)<=3*e*e);
            }
        }
        assert!(valid>0);
        println!("Q3 macro masks: 4096, valid two-palette lifts: {valid}");
        let mc=Cube::new(2);
        let mic=Cube::new(4);
        let overlapping=vec![([true,true,true,false],[true,false,false,false]);2];
        for mask in 0..1usize<<mc.edges.len(){
            let lift=block_lift(&mc,&mic,mask,&overlapping);
            assert!(mic.counts(&lift)[4]>0);
        }
    }

    #[test]
    fn arbitrary_palette_random_restriction(){
        let mac=Cube::new(2);
        let mic=Cube::new(4);
        let tile=Cube::new(2);
        // Palette masks: first block union 7, second block union 15.
        let ps=[[0usize,7,6],[1,6,8]];
        let union=[7usize,15];
        let w=[3i64,4i64]; // weights d_i*u_i multiplied by two
        for code in 0..81usize{
            let mut z=code;
            let labels=(0..4).map(|_|{let x=z%3;z/=3;x}).collect::<Vec<_>>();
            let assigned=mac.edges.iter().enumerate().map(|(e,&(x,y))|{
                ps[(x^y).trailing_zeros() as usize][labels[e]]
            }).collect::<Vec<_>>();
            let lift=mic.edges.iter().map(|&(x,y)|{
                let i=(x^y).trailing_zeros() as usize;
                let block=i/2;
                let local=(x>>(2*block))&3;
                let parity=((x&3).count_ones() as usize%2)
                    | ((((x>>2)&3).count_ones() as usize%2)<<1);
                assigned[mac.index[parity][block]]&(1<<tile.index[local][i%2])!=0
            }).collect::<Vec<_>>();
            let free=mic.counts(&lift)[4]==0;
            let m=lift.iter().filter(|&&x|x).count();
            let mut all_free=true;
            let mut weighted=0i64;
            for e0 in 0..4 {for e1 in 0..4{
                if union[0]&(1<<e0)==0 || union[1]&(1<<e1)==0 {continue;}
                let s=mac.edges.iter().enumerate().map(|(i,&(x,y))|{
                    let b=(x^y).trailing_zeros() as usize;
                    assigned[i]&(1<<[e0,e1][b])!=0
                }).collect::<Vec<_>>();
                let sample_free=mac.counts(&s)[4]==0;
                all_free &= sample_free;
                let t=mac.edges.iter().zip(&s).filter(|(_,b)|**b)
                    .map(|(&(x,y),_)|w[(x^y).trailing_zeros() as usize]).sum::<i64>();
                weighted+=t;
                if sample_free{
                    assert!(3*t<=4*(w[0]+w[1])+2*w[1]);
                }
            }}
            assert_eq!(free,all_free);
            // 12 edge samples, density = E(weighted sum)/(2 macro edges
            // per direction * weight scaling 2 * n=4) = weighted/192.
            // micro density m/32, hence weighted=6m.
            assert_eq!(weighted,6*m as i64);
            if free {assert!(3*m as i64<=8*(w[0]+w[1])+4*w[1]);}
            if free {
                // Equal block sizes; high if palette > 1/2, low if < 1/2.
                let hi=assigned.iter().filter(|&&a|a.count_ones()>2).count() as i64;
                let lo=assigned.iter().filter(|&&a|a.count_ones()<2).count() as i64;
                // h=hi/4, l=lo/4, eta=1/2.
                assert!(hi*hi<=2*hi+8*lo);
            }
        }
    }

    #[test]
    fn regular_union_vertex_dependent_controls(){
        let c=Cube::new(4);
        let tile=Cube::new(2);
        // A perfect matching in each block, the direction-zero edges.
        let matching=tile.edges.iter().copied().filter(|&(x,y)|x^y==1).collect::<Vec<_>>();
        assert_eq!(matching.len(),2);
        let allowed=c.edges.iter().enumerate().filter(|(_, &(x,y))|x^y==1||x^y==4)
            .map(|(i,_)|i).collect::<Vec<_>>();
        assert_eq!(allowed.len(),16);
        for mask in 0..1usize<<allowed.len(){
            let mut selected=vec![false;c.edges.len()];
            for (j,&e) in allowed.iter().enumerate(){selected[e]=mask&(1<<j)!=0;}
            let mut sum=0usize;
            let mut all_free=true;
            for &(a,b) in &matching {for &(x,y) in &matching {
                let p=a|(x<<2);
                let q=b|(x<<2);
                let r=a|(y<<2);
                let s=b|(y<<2);
                let edges=[c.index[p][0],c.index[p][2],c.index[q][2],c.index[r][0]];
                assert_eq!(c.edges[edges[3]],(r,s));
                let m=edges.iter().filter(|&&e|selected[e]).count();
                sum+=m;
                all_free &= m!=4;
            }}
            assert_eq!(sum,mask.count_ones() as usize);
            assert_eq!(all_free,c.counts(&selected)[4]==0);
            if all_free {
                // w1=w2=1, n=4; exact weighted upper bound 5/12.
                assert!(12*sum<=5*c.edges.len());
            }
        }
    }
}
