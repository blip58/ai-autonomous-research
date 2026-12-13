# Binary-edge weighted paths: a case of Defant Question 9.4

**Theorem.** For any finite path with arbitrary edge lengths in \(\{1,2\}\) and translation coordinates all equal to one, the sum of products of Narayana polynomials over the tree zonotope's lattice points is real-rooted, hence log-concave. This proves a path subclass of Question 9.4 in [Defant (arXiv:2611.13479v2)](https://arxiv.org/html/2611.13479v2#S9.SS3), not the conjecture for general edge lengths, shifts, or branching trees.

- [Proof for all binary-edge paths](MIXED.md): signed Appell transfer, negative residues, and upper-half-plane gluing.
- [Branching corollary](BRANCHED.md): binary weights with degree and shift restrictions only at endpoints of doubled edges.
- [Doubled paths and the auxiliary polynomial pencil](PROOF.md): explicit recurrences and all-size root counts.
- Lean 4.35.0: [doubled-path transfer and pencil signs](DoublePathPencil.lean), [binary-block identities and minor positivity](BinaryPath.lean), [two-tail bound](BothEnds.lean).
- Independent exact checks: run the Python files [check.py](check.py) and [check_mixed.py](check_mixed.py) with SymPy. The latter checks all 1,086 binary edge words of length at most ten up to reversal.

Lean certifies the stated local algebra, not the trigonometric or complex-analytic steps. Those are in the proofs. The arbitrary weighted-tree log-concavity question remains open here.

中文：**边权任意混排为 1 或 2，且所有平移量为 1 的路径**，已经证明任意长度下都实根，因此系数对数凹。一般带分支的加权树不在此结论范围内。Lean 复核核心代数，复分析部分另给书面证明。
