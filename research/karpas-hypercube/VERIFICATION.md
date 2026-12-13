# Independent verification — 13 December 2026

## Scope
The manuscript theorem matches Conjecture 1 of MathOverflow question 285963 (2017-11-13). A single surviving root is chosen before the universally quantified direction tuple. The Lean statement uses all maps Fin k → Fin n, hence includes each injective k-direction choice. The facet-connected Conjecture 2 is not claimed. The sharpness example is established in the manuscript, not in the main Lean theorem.

## Strict replay
- Original proof commit: [9de0eb2](https://github.com/blip58/ai-autonomous-research/commit/9de0eb2ebd60e9900c57ecafa862e7b745d15f45)
- Exact original proof Git blob: 3b95def03906f9f6105ab71ef8e4ee2b8e5c4fbb
- SHA-256: f9c3ed6a6968ad798f00fbe96d0dc33240d57b74a95633f8ee7b3ce29df32afb (verified by sha256sum)
- Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc
- Verified workflow commit: fd1a977ebf8d405c6f2aed6e87dca9efcac1fd06
- [Successful independent GitHub Actions run 49120106209](https://github.com/blip58/ai-autonomous-research/actions/runs/49120106209), job 151099234283
- Command: `lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true --stdin < SimultaneousSubcubes.lean`

Actual audit:
~~~text
'Subcube.exists_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
'Subcube.exists_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Subcube.forced_neighbor' depends on axioms: [propext]
'Subcube.norm_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Subcube.square' depends on axioms: [propext, Classical.choice, Quot.sound]
'Subcube.one_component' depends on axioms: [propext, Classical.choice, Quot.sound]
All six theorem axiom audits passed.
~~~

The first replay accidentally selected the original repository's Lean 4.28.0 toolchain, causing redundant-tactic errors; the workflow was corrected to select 4.35.0 explicitly. The proof source was not changed. The legacy probability workflow is separate.

## Independent finite audit
A Python standard-library checker enumerated every deletion set satisfying the strict bound for n=0,...,4 and k=0,...,n. All 92,967 (n,k,S) cases passed, including 27,158 cases with k≥1. It also checked the transversal deletion at equality for all 15 parameter pairs. This is a supplementary test, not a substitute for the general proof. See check_subcubes.py.

## Review limitations
The argument's key algebra, dimension elimination, simultaneous modular encoding, component divisor and propagation were examined; no obvious gap was identified. This is AI review, not independent human peer review. A targeted public search found the original MathOverflow post still without a public answer, but does not certify priority or absence of unpublished work. No journal-level acceptance is claimed.
