# AI Autonomous Research

An AI-assisted exploratory research notebook inspired by [codex-research-pipeline](https://github.com/wjmdd/codex-research-pipeline), independent of that project.

## 最新证明 / Latest verified results

| 证明 / Proof | 结论 / Result | 验证 / Verification |
|---|---|---|
| [012 — Karpas 超立方体猜想 / Karpas hypercube conjecture](research/karpas-hypercube/README.md) | 完整证明 2017 年原帖猜想 1：删点少于阈值时，同一普通连通分量包含所有方向的指定维数子立方体；不涉及猜想 2。 | [Lean 完整证明](research/karpas-hypercube/SimultaneousSubcubes.lean) |
| [009 — 加权树 Narayana 多项式 / Weighted-tree Narayana polynomials](research/narayana-weighted-star/README.md) | 216 个顶点的星形树给出 Defant 问题 9.4 实根性反例；不涉及对数凹性。 | [Lean 证书](research/narayana-weighted-star/WeightedStarCertificate.lean) · [独立 Python 复核](research/narayana-weighted-star/verify.py) |
| [010 — 量子图态验证 / Graph-state verification](research/graph-state-local-cover/PROOF.md) | 21 个顶点的反例推翻 Dangniam–Han–Zhu 猜想 1：三项指标为 (3, 4, 4)。 | [Lean 证书](research/graph-state-local-cover/LocalCoverWitness.lean) · [复现与验证说明](research/graph-state-local-cover/PROOF.md#reproduction) |
| [011 — Sinclair 图拟阵族 / Sinclair graphic matroids](research/sinclair-graphic-family/README.md) | 证明所有 $G_t$（$t\ge3$）的加权 Hilbert 系数严格对数凹、缺陷序列单峰；不涵盖任意拟阵。 | [Lean：严格对数凹](research/sinclair-graphic-family/StrictMinConvolution.lean) · [Lean：单峰性](research/sinclair-graphic-family/DefectUnimodality.lean) |

009 和 010 都有完整的数学反例论证和 Lean 内核检查过的有限计算证书。一般数学归约写在证明正文中，并非整篇端到端形式化；未做同行评审。011 的两个闭式系数定理均经 Lean 内核核验，图拟阵到闭式公式的归约见正文。

## Experiments 005–008 — named conjecture round (four Lean jobs passed)

[![Named conjecture partial results](https://github.com/blip58/ai-autonomous-research/actions/workflows/named-conjectures.yml/badge.svg)](https://github.com/blip58/ai-autonomous-research/actions/workflows/named-conjectures.yml)

| Project | Result | Research status |
|---|---|---|
| [005 — Erdős 424](experiments/005-erdos-424/README.md) | At least 3^j distinct generated integers ≤40·8^j | Weaker than known 2026 result |
| [006 — Erdős–Straus](experiments/006-erdos-straus/README.md) | All integers n≥2 outside 1 mod 24 have a solution | Classical partial result |
| [007 — Collatz](experiments/007-collatz-certificates/README.md) | Infinite residue-class descent certificate calculus | Classical method; conjecture remains open |
| [008 — TxGraffiti 4](experiments/008-txgraffiti-4/README.md) | All friendship graphs F_m, m≥4, refute the proposed inequality | Independent formalization of known refutation |

[Successful four-job Lean run](https://github.com/blip58/ai-autonomous-research/actions/runs/48966154926) · [Axiom audit and verification record](experiments/NAMED-CONJECTURES-VERIFICATION.md).

No claim of four new conjecture solutions: this round verifies two classical partial results, an elementary lower bound weaker than a known result, and a known complete refutation.

## Experiment 004 — general multipoint packing bound (optimal leading coefficient, Lean verified)

[![Packing cut bound](https://github.com/blip58/ai-autonomous-research/actions/workflows/packing-cuts.yml/badge.svg)](https://github.com/blip58/ai-autonomous-research/actions/workflows/packing-cuts.yml)

- [Research note: two-sided theorem, sharp coefficient, and two-cluster stability](experiments/004-packing-cuts/README.md)
- [Lean source, including finite witnesses and rational-slope obstruction](experiments/004-packing-cuts/PackingCuts.lean)
- [Verification record](experiments/004-packing-cuts/VERIFICATION.md)
- [Successful GitHub Actions run](https://github.com/blip58/ai-autonomous-research/actions/runs/48964569653)
- [Independent exact enumeration](experiments/004-packing-cuts/check_atlas.py)

For any connected graph, any k≥1, packing number h and r selected distinct vertices, the distance-sum extremum lies between C+((k+1)h−2)B and 2kC+(k+1)(h−1)B, where C=binom(r,2), B=floor(r²/4). Its leading coefficient (k+1)B is optimal. Both bounds, the exact packing of the finite witness, and the rational-slope obstruction are Lean-verified in the connected integer metric model. A two-cluster stability result is mathematically proved and independently tested, not fully formalized. Related 2010 average-distance literature requires further review; novelty and journal significance are unconfirmed.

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
