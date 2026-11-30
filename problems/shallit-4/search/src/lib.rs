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

#[cfg(test)]
mod replacement_tests{
    // Letters 0,1 encode Nicol's 1,2; 2 encodes #, 3 encodes @.
    fn apply(t:&[usize],mut p:usize,w:&[usize])->usize{
        for &a in w{p=t[4*p+a];}p
    }
    fn bits(s:usize,k:usize)->Vec<usize>{(0..k).map(|i|s>>i&1).collect()}
    fn eligible(map:&[usize],k:usize)->usize{
        (0..1<<k).filter(|&s|(0..1<<k).any(|t|map[s]==map[t]&&(t&!s)!=0)).count()
    }
    #[test]
    fn fiber_bound_exhaustive(){
        let k=3;
        for code in 0..65536usize{
            let map:Vec<_>=(0..8).map(|i|(code>>(2*i))&3).collect();
            assert!(eligible(&map,k)>=4);
        }
    }
    fn block(s:usize,k:usize,ell:usize)->Vec<usize>{
        let mut x=bits(s,k);x.extend(std::iter::repeat(1).take(ell));x.push(2);x
    }
    #[test]
    fn greedy_replacement_n2(){
        let k=3;let tables:Vec<Vec<usize>>=(0..256).map(|t|bits(t,8)).collect();
        let mut triples=vec![];
        for d in 0..256{for p in 0..2{for q in 0..2{triples.push((d,p,q));}}}
        let mut witness=vec![None;triples.len()];
        let mut prefix=vec![];let mut rounds=0;
        while witness.iter().any(Option::is_none){
            let remaining=witness.iter().filter(|x|x.is_none()).count();
            let maps:Vec<Vec<(usize,usize)>>=triples.iter().map(|&(d,p,q)|{
                let t=&tables[d];let p=apply(t,p,&prefix);let q=apply(t,q,&prefix);
                (0..1<<k).map(|s|{let x=bits(s,k);(apply(t,p,&x),apply(t,q,&x))}).collect()
            }).collect();
            let mut best=vec![];let mut chosen=(0,0);
            for ell in 0..k{for s in 0..1<<k{
                if s>>ell&1!=0{continue;}
                let wins:Vec<_>=maps.iter().enumerate().filter_map(|(i,m)|{
                    if witness[i].is_some(){return None;}
                    (0..1<<k).find(|&t|t>>ell&1!=0&&m[s]==m[t]).map(|t|(i,t))
                }).collect();
                if wins.len()>best.len(){best=wins;chosen=(s,ell);}
            }}
            assert!(best.len()*k>=remaining);
            let (s,ell)=chosen;let offset=prefix.len();
            for (i,t) in best{witness[i]=Some((offset,block(t,k,ell)));}
            prefix.extend(block(s,k,ell));rounds+=1;
            assert!(rounds<=25);
        }
        for (i,&(d,p,q)) in triples.iter().enumerate(){
            let (offset,y)=witness[i].as_ref().unwrap();
            let mut h=prefix.clone();h[*offset..*offset+y.len()].copy_from_slice(y);
            assert_ne!(prefix,h);
            assert_eq!(y[y.len()-1-k],1);
            assert_eq!(prefix[*offset+y.len()-1-k],0);
            assert_eq!(apply(&tables[d],p,&prefix),apply(&tables[d],p,&h));
            assert_eq!(apply(&tables[d],q,&prefix),apply(&tables[d],q,&h));
        }
        println!("N=2 universal replacement: {rounds} blocks, {} letters, {} triples",prefix.len(),triples.len());
    }
}

/// Given explicit complete transformations on n states, find a word of
/// minimum rank using pair-graph BFS and successive compression.
/// Returned symbols index the supplied transformations. Budget charges
/// pair-graph edges and image updates; no incomplete result is returned.
pub fn minimum_rank_word(n:usize, generators:&[Vec<usize>], mut work:usize)
    ->Result<(Vec<usize>,usize),Error>{
    use std::collections::VecDeque;
    if n==0 || generators.iter().any(|g|g.len()!=n || g.iter().any(|&x|x>=n)){
        return Err(Error::InvalidInput);
    }
    let cells=n.checked_mul(n).ok_or(Error::Overflow)?;
    let edges=cells.checked_mul(generators.len()).ok_or(Error::Overflow)?;
    work=work.checked_sub(edges).ok_or(Error::Budget)?;
    // Reverse pair graph. Canonical pair index a*n+b, a<=b.
    let mut pred=vec![Vec::<(usize,usize)>::new();cells];
    for a in 0..n{for b in a..n{for (i,g) in generators.iter().enumerate(){
        let (x,y)=(g[a].min(g[b]),g[a].max(g[b]));
        pred[x*n+y].push((a*n+b,i));
    }}}
    let mut next=vec![None;cells];let mut seen=vec![false;cells];
    let mut queue=VecDeque::new();
    for a in 0..n{seen[a*n+a]=true;queue.push_back(a*n+a);}
    while let Some(v)=queue.pop_front(){
        for &(u,i) in &pred[v]{
            if !seen[u]{seen[u]=true;next[u]=Some((v,i));queue.push_back(u);}
        }
    }
    let mut image:Vec<_>=(0..n).collect();
    let mut word=vec![];
    loop{
        let mut pair=None;
        for (j,&b) in image.iter().enumerate(){for &a in &image[..j]{
            work=work.checked_sub(1).ok_or(Error::Budget)?;
            if seen[a*n+b]{pair=Some(a*n+b);break;}
        }if pair.is_some(){break;}}
        let Some(mut p)=pair else{return Ok((word,image.len()));};
        let old=image.len();
        while let Some((v,i))=next[p]{
            work=work.checked_sub(image.len()).ok_or(Error::Budget)?;
            for x in &mut image{*x=generators[i][*x];}
            image.sort_unstable();image.dedup();
            word.push(i);p=v;
        }
        debug_assert!(image.len()<old);
    }
}

#[cfg(test)]
mod rank_tests{
    use super::*;
    use std::collections::{BTreeSet,VecDeque};
    fn exhaustive_rank(n:usize,g:&[Vec<usize>])->usize{
        let start=(1usize<<n)-1;
        let mut seen=BTreeSet::from([start]);let mut q=VecDeque::from([start]);
        let mut best=n;
        while let Some(v)=q.pop_front(){
            best=best.min(v.count_ones() as usize);
            for t in g{
                let u=(0..n).filter(|&j|v>>j&1!=0).fold(0,|s,j|s|(1<<t[j]));
                if seen.insert(u){q.push_back(u);}
            }
        }
        best
    }
    #[test]
    fn minimum_rank_pair_graph_oracle(){
        let n=3usize;
        let maps:Vec<Vec<usize>>=(0..27).map(|mut i|{(0..n).map(|_|{let x=i%3;i/=3;x}).collect()}).collect();
        for a in &maps{for b in &maps{
            let g=[a.clone(),b.clone()];
            let (word,rank)=minimum_rank_word(n,&g,10000).unwrap();
            assert_eq!(rank,exhaustive_rank(n,&g));
            assert!(word.len()<=(n-rank)*n*(n-1)/2);
            let mut image:Vec<_>=(0..n).collect();
            for i in word{for j in &mut image{*j=g[i][*j];}image.sort_unstable();image.dedup();}
            assert_eq!(image.len(),rank);
        }}
        assert_eq!(minimum_rank_word(3,&[vec![0,1,2]],0),Err(Error::Budget));
        assert_eq!(minimum_rank_word(3,&[],100).unwrap(),(vec![],3));
    }
}

/// Pattern-occurrence automaton: state i<m stores longest matching
/// prefix length, state m is absorbing. All states participate in rank.
pub fn substring_generators(pattern:&[u8],alphabet:usize)->Result<Vec<Vec<usize>>,Error>{
    if pattern.is_empty()||alphabet==0||alphabet>256||
        pattern.iter().any(|&c|c as usize>=alphabet){return Err(Error::InvalidInput);}
    let m=pattern.len();
    let mut g=vec![vec![m;m+1];alphabet];
    for i in 0..m{for a in 0..alphabet{
        let mut text=pattern[..i].to_vec();text.push(a as u8);
        g[a][i]=(0..=text.len().min(m)).rev()
            .find(|&j|text.ends_with(&pattern[..j])).unwrap();
    }}
    Ok(g)
}
#[cfg(test)]
mod universal_suffix_tests{
    use super::*;
    fn words(n:usize)->impl Iterator<Item=Vec<u8>>{
        (0..1usize<<n).map(move |m|(0..n).map(|i|((m>>i)&1) as u8).collect())
    }
    fn rank(g:&[Vec<usize>],w:&[u8])->usize{
        let mut image:Vec<_>=(0..g[0].len()).collect();
        for &a in w{
            for x in &mut image{*x=g[a as usize][*x];}
            image.sort_unstable();image.dedup();
        }
        image.len()
    }
    #[test]
    fn reset_iff_pattern_occurs(){
        let mut checked=0;
        for m in 1..=4{for p in words(m){
            let g=substring_generators(&p,2).unwrap();
            assert_eq!(rank(&g,&p),1);
            for n in 0..=8{for w in words(n){
                assert_eq!(rank(&g,&w)==1,w.windows(m).any(|s|s==p));
                checked+=1;
            }}
        }}
        assert_eq!(checked,15330);
    }
    #[test]
    fn delimiter_block_lower_bound(){
        // All unconstrained binary payloads of length 5 are legal
        // bad blocks for a language requiring '#'; '@' is letter 3.
        for p in words(3){
            let g=substring_generators(&p,4).unwrap();
            let mut payload=p.clone();payload.resize(5,1);
            let mut block=vec![3];block.extend(payload);
            assert_eq!(rank(&g,&block),1);
            for w in words(5){
                let mut word=vec![3];word.extend(&w);
                assert_eq!(rank(&g,&word)==1,w.windows(3).any(|s|s==p));
            }
        }
    }
}

#[cfg(test)]
mod constant_fraction_tests {
    #[test]
    fn forced_coordinate_count() {
        let k=16usize;let size=1usize<<k;
        let maps:Vec<Box<dyn Fn(usize)->usize>>=vec![
            Box::new(|_|0), Box::new(|s|s&3),
            Box::new(|s|if s==0xffff{1}else if s&0xff==0xff{2}else{0}),
            Box::new(|s|(s.count_ones() as usize)%4),
            Box::new(|s|((s.wrapping_mul(2654435761))>>14)&3),
        ];
        for f in maps {
            // Bits are encoded as 1 for the required good letter here.
            let mut forced=[size-1;4];let mut count=[0usize;4];
            for s in 0..size{let c=f(s);forced[c]&=s;count[c]+=1;}
            let small:usize=count.iter().filter(|&&n|n<(1<<(3*k/4))).sum();
            assert!(small<=size/4);
            let bad:usize=(0..4).map(|c|count[c]*forced[c].count_ones() as usize).sum();
            let total=k*size/2;
            assert!(8*(total-bad)>=total);
            // Direct count of good choices whose coordinate is not forced.
            let good:usize=(0..size).map(|s|(s&!forced[f(s)]).count_ones() as usize).sum();
            assert_eq!(good,total-bad);
        }
    }
}
