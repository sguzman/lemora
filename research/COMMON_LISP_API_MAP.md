# Active Rust-to-Lisp API disposition (L3 closure)

Baseline: pinned source blobs in ../common-lisp-migration.json. This is a semantic API mapping, not Rust ABI compatibility. All public computational families below have Lisp implementations; verification is bounded differential parity, not a universal equivalence theorem. Method receivers become explicit first arguments. Keyword verdicts and multiple values replace Rust enums/records; integer masks replace boolean vectors. Cons trees are immutable by contract; exact arithmetic deliberately extends usize without overflow. The Rust engine stays frozen as an independent oracle.

| Rust public contract | Common Lisp |
|---|---|
| Term, Template, app, node, Side, Order | :s, nonnegative hole, app, :l/:r, *orders* |
| Term::leaves, at, redexes, contract, step | leaves, term-at, redexes, contract, step |
| Template::erase, protected | erase-term, protected-p |
| reachable, explore, future_states | reachable, explore, future-states |
| Automaton validation, eval, split_states/event, realized | make-automaton, automaton-eval, split-states, split-event-p, realized |
| s_step_pairs, s_forward_closed, s_excludes_event | s-step-pairs, s-forward-closed-p, s-excludes-event-p |
| language_bound, intersection, invariant_slice_event | language-bound, automaton-intersection, invariant-slice-event |
| zachos_seed, zachos_event, zachos_config_states/event, compositional_states | zachos-seed, zachos-event, zachos-config-states/event, compositional-states |
| normal_form_states, certified_divergent_states, normalization_automaton, normalizes | normal-form-states, certified-divergent-states, normalization-automaton, normalizes-p |
| explore_certified, explore_normalization, classify_protection, tower_protection | explore-certified, explore-normalization, classify-protection, tower-protection |
| develop, exposure_trace, exposure_probe | develop, exposure-trace, exposure-probe |
| finite_protected, certified_permanent_protection, compositional_protection | finite-protected-p, certified-permanent-protection-p, compositional-protection-p |
| SymbolicAlgebra, eval, realized, step_pairs, unsafe_states, protection_kernel, certifies | make-symbolic-algebra, symbolic-eval, symbolic-realized, symbolic-step-pairs, unsafe-states, protection-kernel, certifies-p |
| compositional_algebra, audit_compositional, minimal_compositional_algebra, audit_mark_union, uncertified_mark_addresses | compositional-algebra, audit-compositional, minimal-compositional-algebra, audit-mark-union, uncertified-mark-addresses |
| origin_exposure, classify_origins | origin-exposure, classify-origins (explicit algebra argument) |
| qqq, qqq_shield, reaches_qqq_shield | qqq, qqq-shield, reaches-qqq-shield |
| HeadShieldProtection::new, certifies, materialize | head-shield-algebra, algebra-accepts-p on head-shield-materialize, head-shield-materialize |
| head_predecessor, entry_distance | head-predecessor, entry-distance (explicit materialized algebra) |
| one_step_states, preimage, quotient, backward_closed | one-step-states, symbolic-preimage, symbolic-quotient, backward-closed-p |
| contextual_preorder, compressed_reflexive_preimage | contextual-preorder, compressed-reflexive-preimage |
| forward_crossings, backward_crossings, is_protection_invariant | crossing-count (direction), protection-invariant-p |
| delayed_protection_seed/family | delayed-protection-seed/family |
| compositional_closure, alternating_safety_extension, language_equivalent | compositional-closure, alternating-safety-extension, symbolic-language-equivalent-p |
| independent_mark_audit, all_single_markings | independent-mark-audit, all-single-markings |
| f3_seed, f3_recurrence_algebra, frontier_tower, frontier_head_family | f3-seed, f3-recurrence-algebra, frontier-tower, frontier-head-family |
| head_observation_search, observation_audit, observation_safety_kernel | head-observation-search, observation-audit, observation-safety-kernel |
| frontier_observation_algebra, unified_frontier_certificate, union_origin_completion | frontier-observation-algebra, unified-frontier-certificate, union-origin-completion |
| head_reachable_states, t14_observation_grammar, t14_extended_certificate, d_family_observation_grammar | head-reachable-states, t14-observation-grammar, t14-extended-certificate, d-family-observation-grammar |
| compact.rs machine/parse/verify/replay_all | read-compact-machine, read-compact-witness, verify-compact, compact-replay.lisp (L4) |

## Explicit limits and remaining obligations

- Private, historical test-only grammar synthesis and exploratory search heuristics are retained in frozen Rust. Existing generated certificates are data, not executable dependencies. L5 must validate all frozen frontier witnesses with Lisp, including the private synthesis outputs, exact input bindings, and residual identities. Do not declare those generation heuristics ported; if needed for resumed active research they must be ported or explicitly retained as scoped helpers before L7.
- Not every original Rust unit test has a one-to-one FiveAM translation. Differential suite and historical census are the L3 behavioral gate; coverage of further proof generation, malformed compact inputs, resource limits and public release interfaces remains L4–L7 work.
- The compact TSV exporter is canonical, not a new Lean proof generator. L4 must verify original byte-for-byte output and exact large integer counts; the unchanged Lean shard compiler remains the proof authority.
- No new mathematical research, no change to existing theorem statements, no Rust deletion. No performance claims until matched L6 measurements.

L3 evidence: run 46297208568 parity job 141453778742, census13 job 141453778532; 188/188 checks, 33,781 byte-identical TSV records, exact census and 14 residuals. Compact replay job 141453778846 passed three witnesses and 27 rejection controls. 
