# Pass 1: modular frontier audit

2026-11-27. Objective: independently reproduce the first residue count and identify
a credible route beyond it. Budget: 46,189 residues, 12 shifts, four primes; one
bounded Rust test in existing CI. No frontier-scale search.

## Evidence and limits

- [Original problem and offer](https://www.erdosproblems.com/latex/647):
  the £25 offer is specifically for an example n > 24, not merely a finite
  exclusion, and not demonstrably for a nonexistence theorem.
- [Hughes's sieve](https://github.com/scottdhughes/erdos647-proof-chain/blob/main/lean/Erdos647SieveCertificate.lean):
  conditional on the known forcing lemmas, n=2520N and the twelve linear
  cofactors (2520/k)N-1 must avoid divisibility by 11,13,17,19.
  Shifts k = 1,2,3,4,5,6,8,9,10,12,18,24.
- Independent enumeration in JavaScript (not Lean) reproduced these local sets:

| p | allowed N mod p |
|---|---|
| 11 | 0 |
| 13 | 0,3 |
| 17 | 0,4,7,8,12,16 |
| 19 | 0,3,6,9,12,14,17,18 |

CRT yields 1*2*6*8 = 96 classes modulo 46189. Direct enumeration independently
returned 96; in particular 11 divides N conditional on the forcing lemmas.
These are known results, not new reductions. Rust regression reproduces the
enumeration; CI pending for that new test. The underlying prime forcing
lemmas have not been independently proved here.

- [Residue partition](https://github.com/scottdhughes/erdos647-proof-chain/blob/main/lean/Erdos647ResiduePartitionStage1.lean)
  reports 55 of 96 closed, leaving 41; its counts use native_decide.
  The upstream package explicitly contains one intentional axiom for closing
  the remaining frontier. Do not import that axiom or treat conditional closure
  as a solution. Full proof and axiom audit not yet reproduced.
- [Stage-1 boundary memo](https://github.com/scottdhughes/erdos647-proof-chain/blob/main/docs/stage1_boundary.md)
  identifies retired approaches and a CRT all-avoid branch for finite sets of
  extra primes larger than the shift prefix. This explains why repeating
  positive-divisibility searches with additional large primes is unlikely to help.

## Next checkpoint

The prize direction favors a constructive witness, whereas finite exclusions and
density reductions alone do not qualify. Review conditional prime-cofactor
constructions and the exact obstruction to extending finite windows to all
shifts. If no concrete route to a witness or genuine structural advance
emerges, park #647 rather than spend more CI on known exclusions. Revisit if
new evidence changes the frontier or award eligibility. No payout claim.
