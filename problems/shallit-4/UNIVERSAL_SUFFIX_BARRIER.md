# Universal minimum-rank suffix: exponential necessary length

2026-11-28 UTC. Informal structural lower bound; no novelty claim. Applies to universal rank words over arbitrary complete tables and to Nicol's original full legal-block alphabet, not automatically to the restricted polynomial alphabet R' from COMMON_RANK_SUFFIX.md.

## Substring detector

Fix an alphabet of size b>=2 and a pattern P of length m>=1. Build a complete automaton with states 0,...,m: before the first occurrence of P, state i is the length of the longest prefix of P that is a suffix of the input so far. State m is absorbing. The transition at i<m on letter a goes to the longest prefix of P that is a suffix of P[0:i]a. This is the classical prefix-pattern detector with absorption. State 0 reaches m exactly on words containing P, by the prefix-suffix invariant. More generally any state i<m can be viewed as starting after reading P[0:i]. If a word w contains P, each such starting history followed by w contains P, so every state reaches m. Conversely, if w omits P, state 0 has not reached m while m stays m. Therefore rank(w)=1 iff w contains P, and the automaton is synchronizing.

A word reaching minimum rank in every N-state complete b-letter table must thus contain every length-(N-1) pattern. A word of length L has at most L-(N-1)+1 distinct such substrings, so L>=b^(N-1)+N-2. This applies even if only synchronizing tables are demanded. A linearized de Bruijn word meets the substring requirement, but that alone does not ensure universal minimum rank: the test family is only a subset of all tables.

## Implication for Nicol's full block alphabet

Use binary payload letters 1,2 and delimiters #,@ (the latter two are ordinary mismatch letters in the pattern detector). Put m=N-1. Assume |z|>=m, as one may ensure by repeating z, which preserves all replacement witnesses by using a replacement in one copy. For each binary pattern P of length m there is a legal block @h with h=P followed by 2-padding to length |z|, because h contains no # and hence lies outside G_k. This block is synchronizing for the detector; minimum rank over the full R alphabet is 1. Thus any common suffix w in R* reaching all R-minimum ranks must contain all 2^m binary patterns, so |w|>=2^(N-1)+N-2. Indeed every binary pattern occurrence lies inside a payload, not across @. With B blocks there are at most B*(|z|-m+1) candidate occurrences, so B>=ceil(2^m/(|z|-m+1)). For polynomial |z| this is still exponential in N.

This rules out polynomial length for the universal full-alphabet suffix. It does NOT rule out exp(O(N)), the target needed to remove a log N factor in Nicol's final lower bound. Nor does it rule out restricted R': those detectors might not have rank 1 over R' if the requisite pattern never occurs in any allowed payload. The lower bound is a genuine constraint on the current proof architecture, not an impossibility theorem for Shallit #4.

## Verification and next steps

Rust adds a prefix-suffix transition constructor and tests reset iff substring occurrence on 15,330 pattern/word pairs, plus delimiter/payload controls. Previous per-table rank CI checked separately. New tests pending. A literature search located standard reset-threshold surveys (Volkov, Synchronization of finite automata, 2022, https://www.mathnet.ru/eng/rm10005), but did not establish prior novelty status of this particular universal-word observation. No claim to new literature frontier.

The outstanding gap is exp(O(N)) versus exp(O(N log N)) for a universal suffix of the special replacement alphabet; the detector argument only shows exp(O(N)) is a plausible best possible order in the full alphabet. Next pursue a targeted construction via short descriptions of mergeable pairs or avoid universal minimum rank altogether, and consolidate auxiliary results in a LaTeX note with supporting Lean lemmas. If no credible full-bound improvement, park with revisit triggers instead of unbounded enumeration.
