# Verification

Lean 4.28.0, Std only, on x86_64 Linux.

`lean -DwarningAsError=true Proof.lean`: exit 0. The pinned runner also returned exit 0. The independent axiom audit passed.

Proof.lean SHA-256: `d5a3f3c1b625b33f78e7af1d013c1729a78d82bdca0cb10890f62943c768afec`

```text
'EgyptianWindow.rank_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'EgyptianWindow.top_numerator' depends on axioms: [propext, Classical.choice, Quot.sound]
'EgyptianWindow.adjacent_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EgyptianWindow.sharp_progression' depends on axioms: [propext, Classical.choice, Quot.sound]
'EgyptianWindow.triple_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'EgyptianWindow.first_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
```
