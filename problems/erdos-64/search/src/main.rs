//! Exact bounded cycle verification; no absence claim on budget exhaustion.
#[derive(Debug)]
struct Graph{adj:Vec<u64>}
#[derive(Debug,PartialEq,Eq)]
enum Outcome{Found(Vec<usize>),Absent,Inconclusive}
impl Graph{
    fn new(n:usize,edges:&[(usize,usize)])->Result<Self,&'static str>{
        if n==0||n>64{return Err("order outside 1..64");}
        let mut adj=vec![0u64;n];
        for &(i,j) in edges{
            if i>=n||j>=n||i==j||adj[i]&(1<<j)!=0{return Err("invalid simple edge");}
            adj[i]|=1<<j;adj[j]|=1<<i;
        }
        Ok(Self{adj})
    }
    fn min_degree(&self)->u32{self.adj.iter().map(|x|x.count_ones()).min().unwrap()}
    fn validates(&self,p:&[usize])->bool{
        if p.len()<4||!p.len().is_power_of_two()||p.iter().any(|&v|v>=self.adj.len()){return false;}
        let mut seen=0u64;
        for i in 0..p.len(){
            let v=p[i];let u=p[(i+1)%p.len()];
            if seen&(1<<v)!=0||self.adj[v]&(1<<u)==0{return false;}
            seen|=1<<v;
        }
        true
    }
    fn search(&self,mut budget:u64)->Outcome{
        let n=self.adj.len();
        let mut len=4;
        while len<=n{
            for root in 0..=n-len{
                let mut p=vec![root];
                let out=self.dfs(root,root,1<<root,len,&mut p,&mut budget);
                if out!=Outcome::Absent{return out;}
            }
            len*=2;
        }
        Outcome::Absent
    }
    fn dfs(&self,root:usize,v:usize,used:u64,len:usize,p:&mut Vec<usize>,budget:&mut u64)->Outcome{
        if *budget==0{return Outcome::Inconclusive;}
        *budget-=1;
        if p.len()==len{
            return if self.adj[v]&(1<<root)!=0{Outcome::Found(p.clone())}else{Outcome::Absent};
        }
        let mut next=self.adj[v]&!used&(!0u64<<root);
        while next!=0{
            let u=next.trailing_zeros() as usize;
            next&=next-1;
            p.push(u);
            let out=self.dfs(root,u,used|(1<<u),len,p,budget);
            p.pop();
            if out!=Outcome::Absent{return out;}
        }
        Outcome::Absent
    }
}
#[test]
fn cycle_controls(){
    for n in [3,4,5,7,8,16,32,64]{
        let e:Vec<_>=(0..n).map(|i|(i,(i+1)%n)).collect();
        let g=Graph::new(n,&e).unwrap();
        assert_eq!(g.min_degree(),2);
        match g.search(2_000_000){
            Outcome::Found(p)=>{assert!(n.is_power_of_two());assert!(g.validates(&p));assert_eq!(p.len(),n);}
            Outcome::Absent=>assert!(!n.is_power_of_two()),
            Outcome::Inconclusive=>panic!("budget unexpectedly exhausted"),
        }
    }
}
#[test]
fn cubic_controls(){
    let g=Graph::new(4,&[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]).unwrap();
    assert_eq!(g.min_degree(),3);
    let Outcome::Found(p)=g.search(1000)else{panic!("K4 witness missing");};
    assert!(g.validates(&p));
    let labels:Vec<u32>=(0..32u32).filter(|x|x.count_ones()==2).collect();
    let mut e=vec![];
    for i in 0..10{for j in i+1..10{if labels[i]&labels[j]==0{e.push((i,j));}}}
    let g=Graph::new(10,&e).unwrap();
    assert_eq!(g.min_degree(),3);
    let Outcome::Found(p)=g.search(100000)else{panic!("Petersen witness missing");};
    assert_eq!(p.len(),8);assert!(g.validates(&p));
}
#[test]
fn validation_and_budget(){
    assert!(Graph::new(0,&[]).is_err());
    assert!(Graph::new(65,&[]).is_err());
    assert!(Graph::new(4,&[(0,0)]).is_err());
    assert!(Graph::new(4,&[(0,1),(1,0)]).is_err());
    assert!(Graph::new(4,&[(0,4)]).is_err());
    let g=Graph::new(4,&[(0,1),(1,2),(2,3),(3,0)]).unwrap();
    assert_eq!(g.search(0),Outcome::Inconclusive);
    assert!(!g.validates(&[0,1,0,1]));
    assert!(!g.validates(&[0,1,2,4]));
    assert!(!g.validates(&[0,1,3,2]));
}
#[test]
fn exhaustive_four_vertex_control(){
    let e=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
    for m in 0..64u64{
        let es:Vec<_>=e.iter().enumerate().filter(|(i,_)|m&(1<<i)!=0).map(|(_,x)|*x).collect();
        let g=Graph::new(4,&es).unwrap();
        let expected=[[0,1,2,3],[0,1,3,2],[0,2,1,3]].iter().any(|p|g.validates(p));
        match g.search(1000){
            Outcome::Found(p)=>{assert!(expected);assert!(g.validates(&p));}
            Outcome::Absent=>assert!(!expected),
            Outcome::Inconclusive=>panic!("unexpected budget"),
        }
    }
}
fn main(){}

#[cfg(test)]
mod cuts;

#[cfg(test)]
mod gadgets;

#[cfg(test)]
mod markstrom;

#[cfg(test)]
mod components;
