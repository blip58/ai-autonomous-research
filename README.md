# AI Autonomous Research

An AI-assisted exploratory research notebook inspired by [codex-research-pipeline](https://github.com/wjmdd/codex-research-pipeline), independent of that project.

## Experiment 001 — bounded variance and transport stability (v3)

- [Research note and two proofs](experiments/001-variance-stability/theorem.md)
- [Literature and novelty audit](experiments/001-variance-stability/references.md)
- [Exact test results](experiments/001-variance-stability/results.txt)
- [Lean proofs and axiom reports](experiments/001-variance-stability/VarianceStability.lean)

For any random variable $X$ in $[0,1]$ and **any** center $c$ in that
interval, let $H=E|X-c|$. Then $\operatorname{Var}(X)\le H(1-H)$.
The proof uses two pointwise bounds and a square identity. At a median
this implies the original stability bound by the one-dimensional transport formula.

The bound is sharp; all equality cases are characterized. An independent CDF proof gives a nonnegative remainder decomposition and extensions to arbitrary bounded intervals and finite Wasserstein orders. The derivation is elementary from classical identities: novelty is **not established**.

## Reproduce

```bash
set -eo pipefail
python -m pip install -r requirements.txt
python -m unittest discover -s tests -v
exp=experiments/001-variance-stability
python "$exp/variance_check.py" | diff -u "$exp/results.txt" -
lake exe cache get
log=$(mktemp)
lake env lean -DwarningAsError=true "$exp/VarianceStability.lean" | tee "$log"
python scripts/audit_axioms.py "$exp/VarianceStability.lean" "$log"
```

Lean and Mathlib are pinned to v4.28.0. See the [verification runs](https://github.com/blip58/ai-autonomous-research/actions/workflows/verify.yml)
for the status of each commit. The Lean statement uses the difference of two
centered moments for variance. Connecting the median to the Wasserstein distance,
classifying equality and extending to other transport orders are paper proofs.
Human review and comprehensive literature review remain outstanding.

## Research workflow

With the optional [Codex Research Pipeline](https://github.com/wjmdd/codex-research-pipeline)
installed, open this repository in Codex and try:

> Use $codex-research-pipeline to find the smallest unverified step in Experiment 001.
> Check the literature, try to falsify the claim, and record the exact Lean statement
> and any remaining gaps. Work locally.

See [AGENTS.md](AGENTS.md) for the evidence to retain on each iteration.
