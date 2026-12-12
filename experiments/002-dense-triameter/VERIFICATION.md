# Verification record

- Date: 2026-12-12
- Lean: 4.28.0, core + Std; no Mathlib
- Verified source commit: [1bbfb89](https://github.com/blip58/ai-autonomous-research/commit/1bbfb892d0d4d3103d64cf53bc87478852e65f97)
- Source blob: e7f852584b9f105e748d10a6d66becb16d10b4cd
- [GitHub Actions run 48962222534](https://github.com/blip58/ai-autonomous-research/actions/runs/48962222534)
- Job: lean-kernel, completed, success
- Compilation: lean -DwarningAsError=true DenseTriameter.lean
- Axiom whitelist audit: success

Exact kernel output:

~~~text
'DenseTriameter.shortest_distance' depends on axioms: [propext, Quot.sound]
'DenseTriameter.perimeter_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DenseTriameter.extremal_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

No sorryAx or user-defined axioms. The earlier run 48962160413 failed on core tactic/syntax compatibility; the corrected source was compiled successfully in the run above. This verification is specific to Experiment 002, not the earlier probability project. Formal correctness does not certify mathematical novelty.
