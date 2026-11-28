//! Exact bounded diagnostics for binary word separation.
//! Complete DFA; partial epsilon-free NFA; initial state 0.
//! No lower bound is returned after budget exhaustion.
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum Model { Dfa, Nfa }
#[derive(Debug,Clone,PartialEq,Eq)]
pub enum Error { InvalidInput, Budget, Overflow }
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Witness {
    pub model: Model,
    pub states: usize,
    // indexed as 2*state+letter; bit masks for NFA, singleton masks for DFA
    pub transitions: Vec<usize>,
    pub final_state: usize,
}
impl Witness {
    pub fn reachable(&self,word:&[u8])->Result<usize,Error>{
        if self.states==0 || self.states>=usize::BITS as usize ||
            self.transitions.len()!=2*self.states || self.final_state>=self.states ||
            self.transitions.iter().any(|&x|x>=1usize<<self.states ||
                (self.model==Model::Dfa && x.count_ones()!=1)) ||
            word.iter().any(|&c|c>1){return Err(Error::InvalidInput);}
        Ok(run(&self.transitions,word))
    }
    pub fn accepts(&self,word:&[u8])->Result<bool,Error>{
        Ok(self.reachable(word)? & (1<<self.final_state)!=0)
    }
}
fn run(table:&[usize],word:&[u8])->usize{
    let mut active=1usize;
    for &c in word{
        let mut next=0usize;
        while active!=0{
            let i=active.trailing_zeros() as usize;active&=active-1;
            next|=table[2*i+c as usize];
        }
        active=next;
    }
    active
}
fn valid_pair(w:&[u8],x:&[u8])->Result<(),Error>{
    if w==x || w.len()!=x.len() || w.iter().chain(x).any(|&c|c>1){
        return Err(Error::InvalidInput);
    }
    Ok(())
}
/// Return a witness accepting w and rejecting x, or None only after
/// exhaustively visiting every k-state transition table. Budget counts tables.
pub fn exact_size(model:Model,k:usize,w:&[u8],x:&[u8],budget:&mut usize)
    ->Result<Option<Witness>,Error>{
    valid_pair(w,x)?;
    if k==0||k>=usize::BITS as usize{return Err(Error::InvalidInput);}
    let radix=match model{Model::Dfa=>k,Model::Nfa=>1usize<<k};
    let mut digits=vec![0usize;2*k];
    let mut table=digits.clone();
    loop{
        *budget=budget.checked_sub(1).ok_or(Error::Budget)?;
        for (out,&v) in table.iter_mut().zip(&digits){
            *out=match model{Model::Dfa=>1usize<<v,Model::Nfa=>v};
        }
        let diff=run(&table,w)&!run(&table,x);
        if diff!=0{
            return Ok(Some(Witness{model,states:k,transitions:table,
                final_state:diff.trailing_zeros() as usize}));
        }
        let mut carry=true;
        for d in &mut digits{
            *d+=1;
            if *d<radix{carry=false;break;}
            *d=0;
        }
        if carry{return Ok(None);}
    }
}
#[derive(Debug,Clone,PartialEq,Eq)]
pub enum Search { Found(Witness), Above(usize) }
/// All smaller sizes are completely excluded before Found is returned.
/// Above(k) means no separator of <=k states; Budget is never Above.
pub fn minimum(model:Model,w:&[u8],x:&[u8],max_states:usize,budget:&mut usize)
    ->Result<Search,Error>{
    valid_pair(w,x)?;
    if max_states>=usize::BITS as usize{return Err(Error::InvalidInput);}
    for k in 1..=max_states{
        if let Some(witness)=exact_size(model,k,w,x,budget)?{
            return Ok(Search::Found(witness));
        }
    }
    Ok(Search::Above(max_states))
}
/// Exact transition table count when representable in usize.
pub fn table_count(model:Model,k:usize)->Result<usize,Error>{
    if k==0||k>=usize::BITS as usize{return Err(Error::InvalidInput);}
    let radix=match model{Model::Dfa=>k,Model::Nfa=>1usize<<k};
    radix.checked_pow((2*k) as u32).ok_or(Error::Overflow)
}
#[cfg(test)]
mod tests{
    use super::*;
    fn words(n:usize)->Vec<Vec<u8>>{
        (0..1usize<<n).map(|m|(0..n).map(|i|((m>>i)&1)as u8).collect()).collect()
    }
    fn size(model:Model,w:&[u8],x:&[u8],limit:usize)->usize{
        match minimum(model,w,x,limit,&mut 500000).unwrap(){
            Search::Found(z)=>{assert!(z.accepts(w).unwrap());assert!(!z.accepts(x).unwrap());z.states}
            Search::Above(k)=>k+1,
        }
    }
    #[test]
    fn directional_asymmetry(){
        let (w,x)=([0,0],[0,1]);
        assert_eq!(size(Model::Nfa,&w,&x,2),1);
        assert_eq!(size(Model::Nfa,&x,&w,2),2);
        assert_eq!(size(Model::Dfa,&w,&x,2),2);
        assert_eq!(size(Model::Dfa,&x,&w,2),2);
    }
    #[test]
    fn table_counts_and_budget(){
        assert_eq!(table_count(Model::Dfa,3),Ok(729));
        assert_eq!(table_count(Model::Nfa,3),Ok(262144));
        assert_eq!(minimum(Model::Dfa,&[0],&[1],1,&mut 1),Ok(Search::Above(1)));
        assert_eq!(minimum(Model::Dfa,&[0],&[1],2,&mut 1),Err(Error::Budget));
        assert_eq!(exact_size(Model::Nfa,1,&[0,1],&[1,0],&mut 3),Err(Error::Budget));
        assert_eq!(exact_size(Model::Nfa,1,&[0,1],&[1,0],&mut 4),Ok(None));
        assert_eq!(minimum(Model::Nfa,&[0],&[0],2,&mut 10),Err(Error::InvalidInput));
        assert_eq!(minimum(Model::Nfa,&[2],&[0],2,&mut 10),Err(Error::InvalidInput));
    }
    // Independent oracle enumerates full accepting subsets, and propagates
    // bool vectors rather than bitset transitions.
    fn oracle(model:Model,w:&[u8],x:&[u8],k:usize)->bool{
        let radix=if model==Model::Dfa{k}else{1<<k};
        for code in 0..table_count(model,k).unwrap(){
            let mut c=code;let mut t=vec![vec![false;k];2*k];
            for row in &mut t{
                let d=c%radix;c/=radix;
                for j in 0..k{row[j]=if model==Model::Dfa{j==d}else{d>>j&1!=0};}
            }
            let reach=|s:&[u8]|{
                let mut a=vec![false;k];a[0]=true;
                for &c in s{
                    let mut b=vec![false;k];
                    for i in 0..k{for j in 0..k{b[j]|=a[i]&&t[2*i+c as usize][j];}}
                    a=b;
                }
                a
            };
            let a=reach(w);let b=reach(x);
            for finals in 0..1usize<<k{
                let accept=|v:&[bool]|(0..k).any(|j|v[j]&&(finals>>j&1!=0));
                if accept(&a)&&!accept(&b){return true;}
            }
        }
        false
    }
    #[test]
    fn independent_accepting_set_oracle(){
        let mut checks=0;
        for n in 1..=4{for w in words(n){for x in words(n){
            if w==x{continue;}
            for k in 1..=2{for model in [Model::Dfa,Model::Nfa]{
                let z=exact_size(model,k,&w,&x,&mut 1000).unwrap();
                assert_eq!(z.is_some(),oracle(model,&w,&x,k));
                if let Some(z)=z{assert!(z.accepts(&w).unwrap());assert!(!z.accepts(&x).unwrap());}
                checks+=1;
            }}
        }}}
        assert_eq!(checks,1240);
    }
    #[test]
    fn reversal_and_dfa_symmetry(){
        for n in 1..=4{for w in words(n){for x in words(n){
            if w==x{continue;}
            let wr=w.iter().copied().rev().collect::<Vec<_>>();
            let xr=x.iter().copied().rev().collect::<Vec<_>>();
            assert_eq!(size(Model::Nfa,&w,&x,2),size(Model::Nfa,&wr,&xr,2));
            assert_eq!(size(Model::Dfa,&w,&x,3),size(Model::Dfa,&x,&w,3));
            assert!(size(Model::Nfa,&w,&x,2)<=size(Model::Dfa,&w,&x,3));
        }}}
    }
    #[test]
    fn witness_validation(){
        let bad=Witness{model:Model::Dfa,states:1,transitions:vec![0,1],final_state:0};
        assert_eq!(bad.accepts(&[0]),Err(Error::InvalidInput));
        let good=Witness{model:Model::Nfa,states:1,transitions:vec![0,1],final_state:0};
        assert!(!good.accepts(&[0]).unwrap());assert!(good.accepts(&[1]).unwrap());
    }
}
