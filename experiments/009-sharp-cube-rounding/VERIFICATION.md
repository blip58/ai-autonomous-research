# Verification

Lean 4.28.0, Std only, on x86_64 Linux.

`lean -DwarningAsError=true Proof.lean`: exit 0. The pinned runner also returned exit 0. The independent axiom audit passed.

Proof.lean SHA-256: `50e56d95c98c455a57d10e98c492134921cf807de516dc793291b3656239512e`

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
'cube_lower_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_floor_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'cube_floor_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
