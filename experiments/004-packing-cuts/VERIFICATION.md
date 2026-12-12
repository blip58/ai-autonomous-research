# Verification record — Experiment 004

- Date: 2026-12-12.
- Lean 4.28.0, core and Std only (no Mathlib).
- [Successfully verified source commit](https://github.com/blip58/ai-autonomous-research/commit/2d75919385336cb450cb590c58bc1bbff6df3b7e); source blob 716116a33aa411c1bc0a2d87d2791045c39e413d.
- [Completed GitHub Actions run 48964569653](https://github.com/blip58/ai-autonomous-research/actions/runs/48964569653), job lean-kernel 150601290617. Compilation and axiom audit both succeeded.

Actual kernel output (standard axioms only):

~~~text
'PackingCuts.product_cap' depends on axioms: [propext, Quot.sound]
'PackingCuts.cut_capacity' depends on axioms: [propext, Quot.sound]
'PackingCuts.cover_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'PackingCuts.universal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PackingCuts.Sharpness.line_packing_bound' depends on axioms: [propext, Quot.sound]
'PackingCuts.Sharpness.lower_witness' depends on axioms: [propext, Quot.sound]
'PackingCuts.Sharpness.line_packing_attains' depends on axioms: [propext, Quot.sound]
'PackingCuts.Sharpness.finite_sharp_family' depends on axioms: [propext, Quot.sound]
'PackingCuts.Sharpness.no_smaller_rational_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

No sorryAx or custom axioms in the audited results. The compiler reported nonfatal unused-simp-argument warnings. Earlier failures involving library compatibility and arithmetic rewriting were corrected before this successful run.

## Independent local Python audit

Run: `python -m pip install networkx==3.6.1`, then `python check_atlas.py`.

~~~text
atlas graphs=995; graph/k cases=2636; subsets=109365; bounds=15382; stability=10111; nonempty balanced path=2236
lower witnesses=528; stability=432; nonempty balanced path=396
~~~

All assertions passed. The atlas enumerates each connected unlabeled graph of orders 2–7, computes all terminal-subset energies once, and compares the maximum for each cardinality to the bound for each k from 1 through the diameter. Packing numbers are computed exactly as maximum clique sizes of the distance-threshold graph. The stability checks use maximizing subsets; the path-blow-up tests cover k=1,...,4, h=1,...,12, r=2,...,12, certifying exact packing size by explicit blocks and separated vertices.

Scope: the two-sided bound and rational-slope obstruction are kernel-checked in the connected integer metric model. Its graph interpretation and the structural two-cluster stability theorem have mathematical proofs in README.md; the latter is not fully formalized. The independent 001 workflow remains failing and is not evidence against 004. Neither novelty nor journal acceptance is certified by Lean.
