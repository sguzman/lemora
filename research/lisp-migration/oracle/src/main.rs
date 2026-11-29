use lemora_pure_s::{Term, Side, Order, Reach, Error, app, reachable};
use lemora_pure_s::symbolic::{Template, Closure, node, explore};
fn trees(n:usize)->Vec<Term>{
    if n==1{return vec![Term::S];}
    let mut out=Vec::new();
    for i in 1..n { for l in trees(i) { for r in trees(n-i) {out.push(app(l.clone(),r));}}}
    out
}
fn code(t:&Term)->String{match t{Term::S=>"S".into(),Term::App(l,r)=>format!("A{}{}",code(l),code(r))}}
fn marked(t:&Term,origin:usize)->Template{
    fn go(t:&Term,i:&mut usize,origin:usize)->Template{match t{
        Term::S=>{let k=*i;*i+=1;if k==origin {Template::Hole(0)} else {Template::S}},
        Term::App(l,r)=>{let a=go(l,i,origin);let b=go(r,i,origin);node(a,b)}
    }}
    go(t,&mut 0,origin)
}
fn mark_code(t:&Template)->String{match t{Template::S=>"S".into(),Template::Hole(n)=>format!("H{};",n),Template::App(l,r)=>format!("A{}{}",mark_code(l),mark_code(r))}}
fn addr(p:&[Side])->String{if p.is_empty(){return "-".into();}p.iter().map(|s|match s{Side::L=>'L',Side::R=>'R'}).collect()}
fn outcome(r:Result<Term,Error>)->String{match r{Ok(t)=>code(&t),Err(Error::LeafLimit)=>"limit".into(),Err(Error::NotRedex)=>"not-redex".into(),Err(e)=>panic!("{e:?}")}}
fn reach(r:Reach)->&'static str{match r{Reach::Yes=>"yes",Reach::No=>"no",Reach::Budget=>"budget"}}
fn automata(){
    use lemora_pure_s::{Automaton, LanguageBound};
    use lemora_pure_s::symbolic::{normalization_automaton, normal_form_states, certified_divergent_states};
    fn mask(v:&[bool])->u64{v.iter().enumerate().fold(0,|m,(i,b)|if *b{m|(1u64<<i)}else{m})}
    let models=[
       Automaton{leaf:0,delta:vec![vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false,false,true]},
       Automaton{leaf:1,delta:vec![vec![0,1],vec![1,0]],accept:vec![true,false]},
       Automaton{leaf:0,delta:vec![vec![1,1],vec![1,1]],accept:vec![true,false]},
       normalization_automaton()
    ];
    for (i,a) in models.iter().enumerate(){
       let pairs=a.s_step_pairs().unwrap();
       let bound=match a.language_bound().unwrap(){LanguageBound::Finite(n)=>n.to_string(),LanguageBound::Infinite=>"infinite".into()};
       println!("A\t{}\t{}\t{}\t{}\t{}\t{}\t{}",i,mask(&a.realized().unwrap()),mask(&normal_form_states(a).unwrap()),mask(&certified_divergent_states(a).unwrap()),pairs.iter().map(|r|mask(r).to_string()).collect::<Vec<_>>().join(","),a.s_forward_closed().unwrap(),bound);
       for n in 1..=8{for t in trees(n){
          let q=a.eval(&t).unwrap();
          println!("E\t{}\t{}\t{}\t{}\t{}\t{}",i,code(&t),q,a.accept[q],mask(&a.split_states(&t).unwrap()),a.split_event(&t).unwrap());
       }}
    }
}
fn symbolic_algebras(){
    use lemora_pure_s::symbolic::{compositional_algebra,minimal_compositional_algebra,audit_mark_union};
    let full=compositional_algebra(1,100).unwrap().unwrap();
    let minimal=minimal_compositional_algebra(100).unwrap().unwrap();
    for (i,a) in [full,minimal].iter().enumerate(){
        let d=&a.algebra;
        let bits=|v:&[bool]|v.iter().map(|x|if *x{'1'}else{'0'}).collect::<String>();
        println!("S\t{}\t{}\t{}\t{}\t{}\t{}",i,d.leaf,a.hole_states[0],bits(&d.accept),bits(&a.unsafe_states().unwrap()),bits(&a.protection_kernel().unwrap()));
        for (q,row) in d.delta.iter().enumerate(){
            println!("T\t{}\t{}\t{}",i,q,row.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(","));
        }
    }
    let audit=audit_mark_union(1000).unwrap().unwrap();
    println!("U\t{}\t{}\t{}",audit.states,audit.transitions,audit.violations);
}
fn main(){
    let orders=[Order::LeftOuter,Order::RightOuter,Order::LeftInner,Order::RightInner,Order::Breadth];
    for n in 1..=8 {for t in trees(n){
        for (o,order) in orders.iter().enumerate(){
            let paths=t.redexes(*order);
            let paths_text=paths.iter().map(|p|addr(p)).collect::<Vec<_>>().join(",");
            let next=paths.iter().map(|p|outcome(t.contract(p,32))).collect::<Vec<_>>().join(",");
            let limited=paths.iter().map(|p|outcome(t.contract(p,n))).collect::<Vec<_>>().join(",");
            println!("R\t{}\t{}\t{}\t{}\t{}",code(&t),o,paths_text,next,limited);
        }
        if n<=6 {for origin in 0..n{
            let m=marked(&t,origin);
            let result=match explore(&m,12,20).unwrap(){Closure::Complete(ts)=>format!("complete:{}",ts.iter().map(mark_code).collect::<Vec<_>>().join(",")),Closure::Unsafe(u)=>format!("unsafe:{}",mark_code(&u)),Closure::Budget=>"budget".into()};
            println!("M\t{}\t{}",mark_code(&m),result);
        }}
        if n<=6{for target in (1..=6).flat_map(trees){for budget in [0,1,16]{
            println!("Q\t{}\t{}\t{}\t{}",code(&t),code(&target),budget,reach(reachable(&t,&target,budget).unwrap()));
        }}}
    }}
    automata();
    symbolic_algebras();
}
