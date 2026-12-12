# AI Autonomous Research

An AI-assisted exploratory research notebook inspired by [codex-research-pipeline](https://github.com/wjmdd/codex-research-pipeline), independent of that project.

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
