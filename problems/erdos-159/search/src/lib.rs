//! Small exact controls, not a Ramsey record search.
#[cfg(test)]
mod tests {
    fn graph(n: usize, mask: u64) -> Vec<u64> {
        let mut a = vec![0; n];
        let mut bit = 0;
        for i in 0..n {
            for j in i+1..n {
                if mask & (1 << bit) != 0 {
                    a[i] |= 1 << j;
                    a[j] |= 1 << i;
                }
                bit += 1;
            }
        }
        a
    }
    fn adjacent(a: &[u64], u: usize, v: usize) -> bool {
        a[u] & (1 << v) != 0
    }
    fn c4_by_walk(a: &[u64]) -> bool {
        let n = a.len();
        for u in 0..n {
            for v in 0..n {
                for w in 0..n {
                    for x in 0..n {
                        if u != v && u != w && u != x && v != w && v != x && w != x
                            && adjacent(a,u,v) && adjacent(a,v,w)
                            && adjacent(a,w,x) && adjacent(a,x,u) { return true; }
                    }
                }
            }
        }
        false
    }
    fn c4_by_codegree(a: &[u64]) -> bool {
        (0..a.len()).any(|i| (i+1..a.len()).any(|j| (a[i]&a[j]).count_ones()>1))
    }
    fn alpha(a: &[u64], allowed: u64) -> u32 {
        let mut best = 0;
        let mut t = allowed;
        loop {
            if t.count_ones()>best && (0..a.len()).all(|v| t & (1<<v)==0 || a[v]&t==0) {
                best=t.count_ones();
            }
            if t==0 {break;}
            t=(t-1)&allowed;
        }
        best
    }
    fn choose2(n: u32) -> u32 { n*n.saturating_sub(1)/2 }
    #[test]
    fn exhaustive_structural_controls() {
        let mut checked=0;
        let mut free=0;
        for n in 1usize..=6 {
            for mask in 0..(1u64 << (n*(n-1)/2)) {
                let a=graph(n,mask);
                checked+=1;
                let c4=c4_by_walk(&a);
                assert_eq!(c4,c4_by_codegree(&a));
                if c4 {continue;}
                free+=1;
                let all=(1u64<<n)-1;
                let independence=alpha(&a,all);
                let delta=a.iter().map(|x|x.count_ones()).max().unwrap();
                assert!(a.iter().map(|x|choose2(x.count_ones())).sum::<u32>()<=choose2(n as u32));
                assert!(2*independence>=delta);
                assert!(independence*(delta+1)>=n as u32);
                for v in 0..n {
                    let neigh=a[v];
                    for u in 0..n {
                        if u!=v {assert!((a[u]&neigh).count_ones()<=1);}
                    }
                    assert!(2*alpha(&a,neigh)>=neigh.count_ones());
                }
                // Remove vertices with current degree < d, record their induced set.
                // Greedy reverse ordering colors that set with d colors.
                for d in 1..=n as u32 {
                    let mut core=all;
                    while let Some(v)=(0..n).find(|&v|core&(1<<v)!=0 && (a[v]&core).count_ones()<d) {
                        core &= !(1<<v);
                    }
                    let removed=all^core;
                    assert!(alpha(&a,removed)*d>=removed.count_ones());
                    assert!((0..n).all(|v|core&(1<<v)==0 || (a[v]&core).count_ones()>=d));
                }
                // Neighborhood union lower bound; centers excluded to get max degree <= k.
                for centers in 1..=all {
                    let k=centers.count_ones();
                    let mut union=0;
                    let mut degree_sum=0;
                    for v in 0..n {
                        if centers&(1<<v)!=0 {union|=a[v];degree_sum+=a[v].count_ones();}
                    }
                    assert!(union.count_ones()+choose2(k)>=degree_sum);
                    let outer=union&!centers;
                    for v in 0..n {
                        if outer&(1<<v)!=0 {assert!((a[v]&outer).count_ones()<=k);}
                    }
                    assert!(alpha(&a,outer)*(k+1)>=outer.count_ones());
                }
            }
        }
        assert_eq!(checked,33867);
        println!("checked {checked} labelled graphs; {free} C4-free");
    }
    #[test]
    fn chords_do_not_hide_cycles() {
        let k4=graph(4,63);
        assert!(c4_by_walk(&k4));
        assert!(c4_by_codegree(&k4));
        let triangle=graph(3,7);
        assert!(!c4_by_walk(&triangle));
        assert_eq!(alpha(&triangle,7),1);
    }
}
