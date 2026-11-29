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
}
