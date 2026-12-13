# Verification

Lean 4.28.0, Std only, on x86_64 Linux.

`lean -DwarningAsError=true Proof.lean`: exit 0. The pinned runner also returned exit 0. The independent axiom audit passed.

Proof.lean SHA-256: `16f9b815803471586612fcd3d09057c5c4da0ec70fb25b34a6e0656d47a7007f`

```text
'CantelliTransport.transport_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
'CantelliTransport.sharp_example' depends on axioms: [propext, Classical.choice, Quot.sound]
'CantelliTransport.sharp_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CantelliTransport.profile_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CantelliTransport.profile_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
