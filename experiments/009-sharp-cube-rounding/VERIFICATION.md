# Verification

Lean 4.28.0, Std only, on x86_64 Linux.

`lean -DwarningAsError=true Proof.lean`: exit 0. The pinned runner also returned exit 0. The independent axiom audit passed.

Proof.lean SHA-256: `272ce37f8dac76caba83ef7dddfe108e1300a58e8b40d3babe851f02d32a4535`

```text
'cube_radius_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_round_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_expect_quadratic' depends on axioms: [Quot.sound]
'cube_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_affine_rounding' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_expect_sum' depends on axioms: [propext]
'cube_joint_rounding' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_two_atom_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_extremal_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_sharp_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_rational_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```
