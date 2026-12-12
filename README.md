# AI Autonomous Research

An AI-assisted exploratory research notebook inspired by [codex-research-pipeline](https://github.com/wjmdd/codex-research-pipeline), independent of that project.

## Experiment 003 — sharp multipoint distances at critical density (Lean upper bound verified)

[![Multipoint extremal proof](https://github.com/blip58/ai-autonomous-research/actions/workflows/multipoint.yml/badge.svg)](https://github.com/blip58/ai-autonomous-research/actions/workflows/multipoint.yml)

- [Research note and sharp construction](experiments/003-critical-density/README.md)
- [Lean graph and abstract list proofs](experiments/003-critical-density/Multipoint.lean)
- [Verification record](experiments/003-critical-density/VERIFICATION.md)
- [Successful kernel check](https://github.com/blip58/ai-autonomous-research/actions/runs/48962934318)

For a connected graph on 2k vertices with minimum degree at least k−1, the sum of all pairwise distances among any r vertices is at most r(r−1)+floor(r/2). This is sharp for 1≤r≤2k−2 by a pair of k-cliques joined by a bridge. The universal bound and shortest-path semantics are Lean-verified; the attaining construction is proved mathematically and independently tested, but not fully formalized. The work addresses a restricted multipoint extension of Hak–Kozerenko's recent questions. Novelty and top-journal significance are not established.

## Experiment 002 — exact triameter in the dense regime (Lean verified)

[![Dense triameter formal proof](https://github.com/blip58/ai-autonomous-research/actions/workflows/dense-triameter.yml/badge.svg)](https://github.com/blip58/ai-autonomous-research/actions/workflows/dense-triameter.yml)

- [Theorem, proof, and reproducibility notes](experiments/002-dense-triameter/README.md)
- [Complete finite-graph Lean formalization](experiments/002-dense-triameter/DenseTriameter.lean)
- [Successful kernel check and axiom audit](https://github.com/blip58/ai-autonomous-research/actions/runs/48962222534) (Lean 4.28.0, commit `1bbfb892d0d4d3103d64cf53bc87478852e65f97`)
- Independent graph-atlas check: 185 graphs, 13 parameter pairs, zero counterexamples.

For an n-vertex graph of minimum degree δ with 2(δ+1)>n and n≥3, the exact maximum triameter is 3, 4 or 6 depending on whether δ=n−1, δ=n−2 or δ≤n−3. Shortest-walk semantics, the universal bound, and an attaining graph of exactly the prescribed degree are kernel-verified. This is an elementary dense subcase of a recent extremal question, not a solution of the full problem. Novelty and journal-level significance are not established.

## Experiment 001 — bounded variance and transport stability (v2)

- [Research note and two proofs](experiments/001-variance-stability/theorem.md)
- [Literature and novelty audit](experiments/001-variance-stability/references.md)
- [Exact test results](experiments/001-variance-stability/results.txt)
- [Lean algebra and finite weighted Jensen](experiments/001-variance-stability/VarianceStability.lean)

The bound is sharp; all equality cases are characterized. An independent CDF proof gives a nonnegative remainder decomposition and extensions to arbitrary bounded intervals and finite Wasserstein orders. The derivation is elementary from classical identities: novelty is **not established**.

## Reproduce

```sh
python -m pip install -r requirements.txt
python experiments/001-variance-stability/variance_check.py
lake update
lake exe cache get
lake env lean experiments/001-variance-stability/VarianceStability.lean
```

Lean/Mathlib are pinned to v4.28.0. Lean sources are drafts until a successful compile is recorded; they cover scalar reductions and finite weighted Jensen, not the complete measure-theoretic statement. Human review and comprehensive literature review remain outstanding.
