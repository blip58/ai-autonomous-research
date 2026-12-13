# Experiments 009–011: discovery-to-Lean pilot

Three independent research attempts, with proofs, Lean code and an explicit axiom audit. These are bounded mathematical results, not claims of new conjecture solutions or publication-level novelty.

| Experiment | Result | Formal scope |
| --- | --- | --- |
| [009: Sharp cube rounding](../009-sharp-cube-rounding/README.md) | Optimal fixed-moment bounds for fair endpoint rounding, including dependent cube coordinates | Positive normalized linear expectation model, coordinate cost sum and both scalar extremal laws; Borel kernels and the metric interpretation are mathematical arguments |
| [010: Egyptian rank window](../010-egyptian-rank-window/README.md) | Exact top-rank two-term underapproximations for a rational family; sharp boundary and a three-term consequence | Natural-number statements with denominators cleared; not the general Erdős–Straus problem |
| [011: Cantelli transport profile](../011-cantelli-transport/README.md) | Sharp squared-cost profile at fixed tail probability and Cantelli deficit | Finite rational weighted laws and couplings to a two-point target; supremum via lower witnesses, not attainment |

## Reproduce

Use Lean 4.28.0 (Std only) and Python 3. From this directory:

```bash
set -e
lean --version
for proof in ../009-sharp-cube-rounding/Proof.lean ../010-egyptian-rank-window/Proof.lean ../011-cantelli-transport/Proof.lean; do
  log="$(mktemp)"
  lean -DwarningAsError=true "$proof" > "$log"
  python3 audit_public.py "$proof" "$log"
  rm "$log"
done
```

All 26 public theorems were rechecked in Lean 4.28.0, with warnings as errors, and their printed axiom dependencies were audited; the per-experiment verification files record proof-source hashes and the raw theorem reports. These are local toolchain results, not a claim that a GitHub Actions workflow ran on this branch.

## Pipeline evaluation

The pinned [research-pipeline runner](https://github.com/wjmdd/codex-research-pipeline/blob/09bbd55e070eb4884472e7000e20154825769c6f/scripts/run_lean_check.py) was run in an isolated temporary Lean project. Its workflow was used as an organizational template; no global Codex skill installation or dashboard startup was needed. A smoke test accepted a genuine proof and rejected a proof containing a missing-proof marker. It also accepted a toy theorem relying on an arbitrary newly declared axiom. Consequently a runner pass alone is not the release criterion. The separate audit checks exactly one Lean axiom report per public theorem and allows only propext, Classical.choice and Quot.sound. No smoke-test false theorem is shipped with the results.
