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
fn algebra_controls(){
    use lemora_pure_s::{Automaton,invariant_slice_event};
    use lemora_pure_s::symbolic::uncertified_mark_addresses;
    // Deterministic exhaustive two-state tables and acceptance masks.
    let mut models=Vec::new();
    for code in 0..16 {for leaf in 0..2{for mask in 0..4{
        let delta=(0..2).map(|i|(0..2).map(|j|(code>>(2*i+j))&1).collect()).collect();
        models.push(Automaton{leaf,delta,accept:(0..2).map(|i|mask&(1<<i)!=0).collect()});
    }}}
    for (i,a) in models.iter().enumerate(){
        let mask=|v:&[bool]|v.iter().enumerate().fold(0,|m,(q,b)|if *b{m|(1usize<<q)}else{m});
        let bound=match a.language_bound().unwrap(){lemora_pure_s::LanguageBound::Finite(n)=>n.to_string(),lemora_pure_s::LanguageBound::Infinite=>"infinite".into()};
        println!("B\t{}\t{}\t{}\t{}\t{}",i,mask(&a.realized().unwrap()),a.s_step_pairs().unwrap().iter().map(|r|mask(r).to_string()).collect::<Vec<_>>().join(","),a.s_forward_closed().unwrap(),bound);
        for j in [0,1,7,31,63,127]{
            let b=&models[j];
            // Symmetric difference is empty iff the languages agree.
            let eq=a.intersection(b,true).unwrap().language_bound().unwrap()==lemora_pure_s::LanguageBound::Finite(0)
                &&b.intersection(a,true).unwrap().language_bound().unwrap()==lemora_pure_s::LanguageBound::Finite(0);
            println!("C\t{}\t{}\t{}",i,j,eq);
        }
    }
    for n in 1..=5{for t in trees(n){for origin in 0..n{
        let m=marked(&t,origin);
        let paths=uncertified_mark_addresses(&m).unwrap();
        println!("P\t{}\t{}",mark_code(&m),paths.iter().map(|p|addr(p)).collect::<Vec<_>>().join(","));
    }}}
    let invariant=Automaton{leaf:0,delta:vec![vec![0]],accept:vec![true]};
    for j in [0,1,7,31,63,127]{for n in 1..=5{for t in trees(n){
        let x=invariant_slice_event(&t,&invariant,&models[j],8).unwrap();
        println!("I\t{}\t{}\t{}",j,code(&t),x.map(reach).unwrap_or("unknown"));
    }}}
}
fn protection_controls(){
    use lemora_pure_s::symbolic::{classify_protection, ProtectionVerdict, develop, exposure_trace, Exposure, finite_protected, certified_permanent_protection, compositional_protection, tower_protection, TowerProtection, explore_normalization, CertifiedClosure};
    fn templates(n:usize)->Vec<Template>{
        if n==1{return vec![Template::S,Template::Hole(0)];}
        let mut out=Vec::new();
        for i in 1..n{for l in templates(i){for r in templates(n-i){out.push(node(l.clone(),r));}}}out
    }
    for n in 1..=6{for t in templates(n){
        let class=match classify_protection(&t,32,128).unwrap(){ProtectionVerdict::FiniteProtected=>"finite-protected".into(),ProtectionVerdict::Unsafe(u)=>format!("unsafe:{}",mark_code(&u)),ProtectionVerdict::ErasureDiverges=>"erasure-diverges".into(),ProtectionVerdict::Budget=>"budget".into()};
        let dev=match develop(&t,128){Ok(u)=>mark_code(&u),Err(Error::LeafLimit)=>"limit".into(),Err(e)=>panic!("{e:?}")};
        let exp=match exposure_trace(&t,3,128).unwrap(){Exposure::Unsafe(u)=>format!("unsafe:{}",mark_code(&u)),Exposure::SafeNormal(u)=>format!("safe-normal:{}",mark_code(&u)),Exposure::Budget=>"budget".into()};
        let tower=match tower_protection(&t){TowerProtection::AlwaysProtected=>"always-protected",TowerProtection::EventuallyUnsafe=>"eventually-unsafe",TowerProtection::OutsideDomain=>"outside-domain"};
        let norm=match explore_normalization(&t,16,128).unwrap(){CertifiedClosure::Complete(ts)=>format!("complete:{}",ts.iter().map(mark_code).collect::<Vec<_>>().join(",")),CertifiedClosure::Unsafe(u)=>format!("unsafe:{}",mark_code(&u)),CertifiedClosure::ErasureDiverges=>"erasure-diverges".into(),CertifiedClosure::Budget=>"budget".into()};
        println!("V\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",mark_code(&t),class,dev,exp,finite_protected(&t),certified_permanent_protection(&t),compositional_protection(&t),tower,norm);
    }}
}
fn preimage_controls(){
    use lemora_pure_s::Automaton;
    use lemora_pure_s::symbolic::{SymbolicAlgebra,HeadShieldProtection,head_shield_algebra,future_states,Future};
    fn templates(n:usize)->Vec<Template>{
        if n==1{return vec![Template::S,Template::Hole(0),Template::Hole(1)];}
        let mut out=Vec::new();
        for i in 1..n{for l in templates(i){for r in templates(n-i){out.push(node(l.clone(),r));}}}
        out
    }
    let a=SymbolicAlgebra{algebra:Automaton{leaf:0,delta:vec![vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false,true,false]},hole_states:vec![1,2]};
    let p=a.preimage(false,5000).unwrap().unwrap();
    let r=a.preimage(true,5000).unwrap().unwrap();
    let q=r.quotient().unwrap();
    let mask=|v:&[bool]|v.iter().enumerate().fold(0,|m,(i,b)|if *b{m|(1usize<<i)}else{m});
    for n in 1..=5{for t in templates(n){
        let f=match future_states(&a.algebra,&t,&[vec![true,true,false],vec![false,true,true]],12,32).unwrap(){
            Future::Exact(v)=>format!("exact:{}",mask(&v)),Future::Unsafe(u)=>format!("unsafe:{}",mark_code(&u)),Future::Budget=>"budget".into()};
        println!("W\t{}\t{}\t{}\t{}\t{}\t{}",mark_code(&t),mask(&a.one_step_states(&t).unwrap()),p.algebra.accept[p.eval(&t).unwrap()],r.algebra.accept[r.eval(&t).unwrap()],q.algebra.accept[q.eval(&t).unwrap()],f);
    }}
    let h=head_shield_algebra().unwrap();
    let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap();
    let gq=g.quotient().unwrap();
    let gp=gq.preimage(true,1500).unwrap().unwrap();
    let gpq=gp.quotient().unwrap();
    println!("H\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",h.accept.len(),h.accept.iter().filter(|&&b|b).count(),g.algebra.accept.len(),g.algebra.accept.iter().filter(|&&b|b).count(),gq.algebra.accept.len(),gp.algebra.accept.len(),gp.algebra.accept.iter().filter(|&&b|b).count(),gpq.algebra.accept.len());
    for (i,m) in [gq,gpq].iter().enumerate(){
        for (j,row) in m.algebra.delta.iter().enumerate(){
            println!("J\t{}\t{}\t{}\t{}",i,j,m.algebra.accept[j],row.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(","));
        }
    }
}
fn extension_controls(){
    use lemora_pure_s::symbolic::{HeadShieldProtection, EntryDistance, HeadProtection,delayed_protection_family};
    let h=HeadShieldProtection::new().unwrap();
    let g=h.materialize(1,300).unwrap().unwrap().quotient().unwrap();
    let raw=g.compressed_reflexive_preimage(1000).unwrap().unwrap();
    let p=raw.quotient().unwrap();
    let c=p.compositional_closure(1000).unwrap().unwrap();
    let j=c.quotient().unwrap();
    println!("K\t{}\t{}\t{}\t{}\t{}\t{}\t{}",raw.algebra.accept.len(),p.algebra.accept.len(),c.algebra.accept.len(),j.algebra.accept.len(),j.forward_crossings().unwrap(),j.backward_crossings().unwrap(),j.is_protection_invariant().unwrap());
    for (i,row) in g.contextual_preorder().unwrap().iter().enumerate(){
        println!("L\t{}\t{}",i,row.iter().map(|x|if *x{'1'}else{'0'}).collect::<String>());
    }
    for (i,row) in j.algebra.delta.iter().enumerate(){
        println!("X\t{}\t{}\t{}",i,j.algebra.accept[i],row.iter().map(|q|q.to_string()).collect::<Vec<_>>().join(","));
    }
    for n in 0..=5{let t=delayed_protection_family(n,1000).unwrap();
        for depth in [0,n]{for cap in [1,10000]{
            let d=match h.entry_distance(&t,depth,cap,1000).unwrap(){EntryDistance::Exact(k)=>format!("exact:{}",k),EntryDistance::NotWithinDepth=>"not-within-depth".into(),EntryDistance::Budget=>"budget".into()};
            let pred=match h.head_predecessor(&t,depth,1000).unwrap(){HeadProtection::Certified{steps,witness}=>format!("certified:{}:{}",steps,mark_code(&witness)),HeadProtection::Unsafe{steps,witness}=>format!("unsafe:{}:{}",steps,mark_code(&witness)),HeadProtection::Unknown=>"unknown".into()};
            println!("Y\t{}\t{}\t{}\t{}\t{}\t{}",n,depth,cap,d,pred,j.algebra.accept[j.eval(&t).unwrap()]);
        }}
    }
}
fn frontier_controls(){
    use lemora_pure_s::symbolic::{f3_recurrence_algebra,frontier_observation_algebra,unified_frontier_certificate,union_origin_completion,head_observation_search,ObservationVerdict,frontier_head_family};
    let f=f3_recurrence_algebra(1,100).unwrap().unwrap();
    let o=frontier_observation_algebra(1);
    let u=unified_frontier_certificate(1000).unwrap().unwrap();
    let c=u.compositional_closure(1000).unwrap().unwrap().quotient().unwrap();
    let b=u.all_single_markings(1000).unwrap().unwrap();
    let v=union_origin_completion(&u,1000).unwrap().unwrap();
    for (i,a) in [&f,&o,&u,&c,&b,&v].iter().enumerate(){
        let d=&a.algebra;let r=if i<4 {Some(a.observation_audit().unwrap())}else{None};
        if let Some(r)=r {println!("F\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",i,d.accept.len(),d.accept.iter().filter(|&&x|x).count(),r.head_pairs,r.argument_pairs,r.head_crossings,r.argument_crossings,r.bad_accepting); }
        for (q,row) in d.delta.iter().enumerate(){println!("G\t{}\t{}\t{}\t{}",i,q,d.accept[q],row.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(","));}
    }
    for (i,a) in [&u,&c].iter().enumerate(){
       let r=a.independent_mark_audit(4000).unwrap().unwrap();println!("D\t{}\t{}\t{}\t{}",i,r.states,r.transitions,r.violations);
    }
    for i in 0..=4{for j in 0..=4{let t=frontier_head_family(i,j,Template::Hole(0)).unwrap();
        println!("Z\t{}\t{}\t{}\t{}",i,j,mark_code(&t),o.algebra.accept[o.eval(&t).unwrap()]);
    }}
    for n in 1..=6{for t in trees(n){for k in 0..n{let m=marked(&t,k);
       let r=match head_observation_search(&m,32,128).unwrap(){ObservationVerdict::Protected{states}=>format!("protected:{}",states),ObservationVerdict::Exposed(t)=>format!("exposed:{}",mark_code(&t)),ObservationVerdict::Unknown=>"unknown".into()};
       println!("N\t{}\t{}",mark_code(&m),r);
    }}}
}
fn frontier14_controls(){
    use lemora_pure_s::Automaton;
    use lemora_pure_s::symbolic::{SymbolicAlgebra,d_family_observation_grammar,t14_observation_grammar,t14_extended_certificate,head_reachable_states};
    let e=t14_extended_certificate(1000).unwrap().unwrap();
    let c=e.compositional_closure(1000).unwrap().unwrap().quotient().unwrap();
    let mut models=vec![t14_observation_grammar(100).unwrap().unwrap(),e,c];
    for id in 1..=13{models.push(d_family_observation_grammar(id,100).unwrap().unwrap());}
    for (i,a) in models.iter().enumerate(){
        let r=a.observation_audit().unwrap();let d=&a.algebra;
        println!("AA\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",i,d.accept.len(),d.accept.iter().filter(|&&v|v).count(),r.head_pairs,r.argument_pairs,r.head_crossings,r.argument_crossings,r.bad_accepting);
        for (q,row) in d.delta.iter().enumerate(){println!("AB\t{}\t{}\t{}\t{}",i,q,d.accept[q],row.iter().map(|q|q.to_string()).collect::<Vec<_>>().join(","));}
    }
    let a=SymbolicAlgebra{algebra:Automaton{leaf:0,delta:(0..7).map(|i|(0..7).map(|j|(2*i+3*j+1)%7).collect()).collect(),accept:vec![false;7]},hole_states:vec![1]};
    for n in 1..=6{for t in trees(n){for k in 0..n{let m=marked(&t,k);
       for cap in [0,1,100]{let r=head_reachable_states(&a,&m,cap,100).unwrap();let mask=r.states.iter().enumerate().fold(0,|m,(i,v)|if *v{m|(1usize<<i)}else{m});
       println!("AC\t{}\t{}\t{}\t{}\t{}",mark_code(&m),cap,mask,r.complete,r.nodes);}
    }}}
}
fn provenance_controls(){
    use lemora_pure_s::symbolic::{origin_exposure,classify_origins,OriginVerdict};
    for n in 1..=8{for t in trees(n){for cap in [1,64,2000]{
        let r=origin_exposure(&t,8,cap).unwrap();
        let mask=r.exposed.iter().enumerate().fold(0,|m,(i,v)|if *v{m|(1usize<<i)}else{m});
        println!("AD\t{}\t{}\t{}\t{}\t{}\t{}",code(&t),cap,mask,r.rounds,r.dag_nodes,r.complete);
    }
    if n<=5{for cap in [1,1000]{
        let r=classify_origins(&t,8,cap).unwrap();
        let v=r.origins.iter().map(|x|match x{OriginVerdict::Certified=>'C',OriginVerdict::Exposed=>'E',OriginVerdict::Unknown=>'U'}).collect::<String>();
        println!("AE\t{}\t{}\t{}\t{}\t{}",code(&t),cap,v,r.rounds,r.dag_nodes);
    }}
    }}
}
fn legacy_controls(){
    use lemora_pure_s::{Automaton,ConfigStates};
    use lemora_pure_s::symbolic::{qqq,qqq_shield,reaches_qqq_shield,audit_compositional};
    let a=Automaton{leaf:1,delta:vec![vec![0,1],vec![1,0]],accept:vec![false,true]};
    let fmt=|r:ConfigStates|match r{ConfigStates::Outside=>"outside".into(),ConfigStates::Budget=>"budget".into(),ConfigStates::Exact(v)=>format!("exact:{}",v.iter().enumerate().fold(0,|m,(i,b)|if *b{m|(1usize<<i)}else{m}))};
    fn tower(k:usize)->Term{let b=app(Term::S,Term::S);let mut t=app(app(Term::S,b.clone()),b.clone());for _ in 0..k{t=app(b.clone(),t);}t}
    for n in 1..=8{for t in trees(n){
       println!("AF\t{}\t{}\t{}",code(&t),qqq(&t),fmt(a.compositional_states(&t,100).unwrap()));
       if n<=6{for k in 0..n{let m=marked(&t,k);println!("AG\t{}\t{}\t{}",mark_code(&m),qqq_shield(&m),reaches_qqq_shield(&m,8,256).unwrap());}}
    }}
    for k in 0..5{for l in 0..5{let t=app(app(Term::S,tower(2)),app(tower(k),tower(l)));
       for cap in [0,100]{println!("AH\t{}\t{}\t{}\t{}",k,l,cap,fmt(a.zachos_config_states(&t,cap).unwrap()));}
    }}
    let r=audit_compositional(100).unwrap().unwrap();
    println!("AI\t{}\t{}\t{}\t{}\t{}\t{}",r.states,r.root_triples,r.contextual_pairs,r.forward_crossings,r.backward_crossings,r.unsafe_accepting);
    println!("AJ\t{}\t{}",reach(a.zachos_event(0).unwrap()),reach(a.zachos_event(100).unwrap()));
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
    algebra_controls();
    protection_controls();
    preimage_controls();
    extension_controls();
    frontier_controls();
    frontier14_controls();
    provenance_controls();
    legacy_controls();
}
