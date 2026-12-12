# Named conjecture round — verification record

Verified commit: [a385610e472e1176b1e913b2228c48a9e2872d67](https://github.com/blip58/ai-autonomous-research/commit/a385610e472e1176b1e913b2228c48a9e2872d67).

[GitHub Actions run 48966154926](https://github.com/blip58/ai-autonomous-research/actions/runs/48966154926): completed, success. All four independent jobs compiled and passed the axiom whitelist (Lean 4.28.0). Actual audit output:

~~~text
'Erdos424.quantitative_growth' depends on axioms: [propext, Quot.sound]
'Egyptian.erdos_straus_standard' depends on axioms: [propext, Quot.sound]
'CollatzCertificates.affine_lift' depends on axioms: [propext, Quot.sound]
'CollatzCertificates.lifted_descends' depends on axioms: [propext, Quot.sound]
'CollatzCertificates.good_residue_descends' depends on axioms: [propext, Quot.sound]
'Friendship.infinite_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

No sorryAx or additional custom axioms in the audited results. Compiler warnings are permitted, compiler errors are not. The Collatz residue census was computed separately (the implication for each valid certificate is formalized). The earlier Experiment 001 workflow remains a separate failing workflow. 

## Research status

| Experiment | Mathematical result | Novelty |
|---|---|---|
| 005 | Quantitative lower bound for Erdős 424 | Weaker than Korsky's 2026 result; independent elementary reconstruction |
| 006 | Erdős–Straus outside 1 mod 24 | Classical partial result |
| 007 | Affine Collatz descent certificates | Classical method, finite census; not general convergence |
| 008 | Infinite family refuting TxGraffiti 4 | Known refutation, independently formalized; no new priority |

No currently open conjecture was fully solved in this round. Do not present the four results as four new conjecture solutions. Exploratory randomized searches for Graffiti.pc 108 and 111 found no counterexample in the attempted samples and do not constitute verification or a proof.
