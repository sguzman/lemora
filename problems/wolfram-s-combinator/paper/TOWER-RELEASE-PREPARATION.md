# Tower-family release preparation

Authorized December 2, 2026; baseline 423f72506616a8fc3cff4de99e2c99d69003ce14. Original notes a01-tower-selector.tex, a02-framed-selector.tex and b02-tower-iterator.tex remain unchanged. Dedicated branch only.

| Claim | Existing Lean declaration |
|---|---|
| Symbolic selector | selector_zero_trace, selector_positive_trace |
| Arbitrary head-path substitution | selector_zero_trace_substitutes, selector_positive_trace_substitutes |
| Normal-register adapter | selector_zero_adapter_framed_lo_trace, selector_positive_adapter_framed_lo_trace |
| Injective syntax | framed_adapter_config_injective |
| Iterator | tower_positive_iterator_lo, tower_zero_iterator_lo |
| Equal-arity dispatch | tower_positive_s_dispatch_residual_lo, tower_zero_s_dispatch_residual_lo, tower_s_dispatch_two_args, tower_s_dispatch_marker_counts |
| Continuation push | tower_positive_s_control_push_lo, tower_zero_s_control_push_lo |
| Specific normalizing orbit | tower_ss_lo_iterates, towerSSIteratedOutput_no_redex |

Read exact signatures and source definitions; HeadSteps and LOSteps are unindexed closures. Explicit derivations, not separately formalized lengths. Historical local evidence from A01_SELECTOR_EVIDENCE.md, A02_CALLING_CONVENTION.md, STATE.md; no fresh kernel or Rust replay. Verify the precise normalizing orbit definition and all adapter formulas against Lean before release. Primary-source Zachos attribution and literature comparison pending. Portable commands unexecuted. PDF compilation/rendering and contributor/rights clearance pending. No supersession or final publication yet.
