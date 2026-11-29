# L1 parity lab

From repository root: `nix develop ./research/lisp-migration -c bash research/lisp-migration/check.sh`.

The nested flake copies the existing exact root lock to avoid triggering unrelated paused research workflows. The Rust oracle is a separate adapter with a path dependency on the unchanged original crate. The independent Lisp implementation uses immutable-by-contract cons trees, arbitrary precision integers, bounded parsing and explicit incomplete outcomes. Prefix interchange: S, A followed by two terms, H followed by decimal label and semicolon. No Lisp reader or eval. CI compares deterministic TSV byte-for-byte. No claim of complete engine parity; L1 only. Research remains paused.
