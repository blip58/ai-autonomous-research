# Mathematical research in this notebook

For research with or without $codex-research-pipeline, keep the evidence in
the relevant experiments/ directory. Start by reading its note and references.

- For each candidate, record the source and date checked, exact known result,
  smallest proposed change, a possible counterexample and a stopping criterion.
  Prefer a tractable missing lemma over large claims with unclear assumptions.
  If the result follows immediately from known facts, label it a corollary.
- Test boundary cases and equality first. Preserve counterexamples and explain
  changed assumptions. Report the grid and denominator for finite tests.
- In Experiment 001, use top-level theorem names and a matching #print axioms
  for each one. Run the README checks. Preserve the exit status of Lean through
  pipes. Record which interpretation or bridge lemmas remain outside Lean.
- In reports, distinguish exact test counts, paper arguments, Lean verification
  at a specific commit and evidence of novelty. Cite the run for that commit.
  A dashboard entry alone cannot establish any of these claims.
