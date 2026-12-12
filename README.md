# AI Autonomous Research

An exploratory AI-assisted research notebook, inspired by [codex-research-pipeline](https://github.com/wjmdd/codex-research-pipeline). This repository is independent of that project.

## Experiments

- [001 — Variance stability on the unit interval](experiments/001-variance-stability/theorem.md): a sharp Wasserstein–variance inequality, with an exact finite search and a natural-language proof. Novelty is not established. The Lean file covers only the algebraic core and has not been compiled.

## Reproduce

```sh
python -m pip install sympy
python experiments/001-variance-stability/variance_check.py
```

To attempt Lean validation, place the Lean file in a compatible Mathlib project and run `lake env lean VarianceStability.lean` from that project. A successful compilation would certify the scalar lemma, not the full probabilistic reduction.

AI-generated exploratory work; human review, literature review and full formalization remain outstanding.
