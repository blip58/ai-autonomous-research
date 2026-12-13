# A graph whose local cover numbers are 3 and 4

**Proposition.** Conjecture 1 of Dangniam, Han and Zhu is false. There is a connected simple graph $G$ on 21 vertices such that
$$
 (\widetilde\chi(G),\widetilde\chi_2(G),\chi_{\rm LC}(G))=(3,4,4).
$$
We use the [original question and its conventions](STATEMENT.md). This is a finite computer-assisted counterexample, not a claim of priority or minimal order.

## Graph and reduction

Number the vertices from 0 through 20. Row $i$ of the adjacency matrix $A$ is encoded by the $i$-th integer below; bit $j$ (least significant bit first) indicates adjacency to vertex $j$.

```
1713500 765776 763297 443169 1749443 451084 781971 1374804 132127
1543402 512839 352962 2065552 1509623 789736 530174 1719878 1652607
1605288 512087 471697
```

This gives a symmetric zero-diagonal matrix, and the graph is connected with 109 edges.

By Eq. (75), the rows of $A_\mu$ are $e_i,A_i,e_i+A_i$ under $Z,X,Y$ respectively. Write $K_\mu=\ker A_\mu$. Lemma 15 and Eq. (118) identify successful verification with $\sum_\mu K_\mu=\mathbb F_2^{21}$. It suffices to use complete settings. In fact, filling in a previously unused site can only enlarge the compatible stabilizer subgroup: an identity factor is compatible with any axis. One may fill in a site with an axis already used there, or choose one if none is used, so this completion does not violate a two-axis restriction.

## Proof

The finite enumeration below gives:

1. $\dim K_\mu\le 7$ for every complete setting, with equality for exactly 40 settings.
2. The following three settings have joint kernel **span** of dimension 21:
```
YXZYZYXYZZXYYXZZXXYXX
YZXZXZZXYZZYZZYYZYYZZ
ZZZYZYYXZYYZYZXZZYXYY
```
3. No triple of the 40 settings with at most two letters at each site has joint span of dimension 21.

By subadditivity of dimension, two settings span at most 14 dimensions. Item 2 therefore gives $\widetilde\chi(G)=3$. A successful triple must have three distinct settings of nullity 7, since a smaller nullity in any one of them would give total dimension at most 20. Item 3 gives $\widetilde\chi_2(G)\ge 4$. In particular, this is a restriction on the number of different axes *at each site*, not a restriction to globally chosen $X,Z$.

For the other direction, perform local complementations in this order:
```
19 8 5 7 17 18 1 15
```
The resulting graph has the following proper four-coloring, indexed by the same vertices:
```
0 1 0 2 2 0 2 2 2 1 1 0 3 3 3 0 1 1 2 3 3
```
At a step with center $v$, each neighbor $i$ has row $A_i$ replaced by $A_i+A_v+e_i$, while the other rows stay fixed. This removes the prospective diagonal toggle and implements exactly local complementation. The displayed coloring yields $\chi_{\rm LC}(G)\le 4$. Proposition 6 gives $\widetilde\chi_2(G)\le\chi_{\rm LC}(G)$: color classes give an $X,Z$ protocol and local Clifford transformations permute the Pauli axes separately at each site. This proves the proposition.

## Finite calculation

The basic checker processes vertices in order, branching once each for $Z,X,Y$. Maintain a binary echelon basis for the prefix rows. If the prefix rank reaches 15 then all extensions have nullity at most 6; skipping the entire suffix is exact. Every other prefix is extended. A length-21 survivor of rank less than 14 would invalidate the certificate. At rank 14, choosing each free coordinate in turn and back-substituting gives a basis of seven kernel vectors.

The basic depth-first search visits 22,346,098 prefix nodes, accounting for all $3^{21}=10,460,353,203$ words including skipped subtrees. Of the $\binom{40}{3}=9,880$ triples, 148 span. Exactly 769 triples use at most two axes at every site, and the maximum joint rank *within these 769* is 18. This last number is not a rank bound for triples drawn from the other settings.

For the Lean check we use a stronger sufficient condition for pruning. If the prefix has rank $r<15$, try to find $t=15-r$ remaining sites whose $2t$ rows $e_i,A_i$ are independent together modulo the prefix. Any choice of one nonzero linear combination per such pair is independent modulo the prefix, since a relation would be a relation among those $2t$ rows. Thus every completion has rank at least 15. The auxiliary test greedily selects independent pairs and **does not prune on failure**. It is impossible when $r<9$, since then $r+2t>21$. This reduces the search to 37,987 prefix nodes in a variant of the C++ checker using the same greedy rule.

## Reading the Lean certificate

The Lean sources check the exact finite computations using kernel reduction. The interpretation of these computations via elementary linear algebra and the source paper's graph-state criterion is given here; the entire quantum theory and a general Gaussian-elimination correctness theorem are not formalized.

- A word uses two 21-bit masks, for $X$ and $Y$ respectively; a bit in neither mask denotes $Z$. Vertices are processed in increasing order.
- Each packed row occupies a 32-bit lane with only its low 21 bits used. The projection operation on nonzero $v$ uses the lowest set bit $p$ of $v$. It xors $v$ into precisely the rows having that bit set. Its kernel on the current row space is the line generated by $v$, so eliminating $v$ this way represents the quotient by that line. To apply it in all lanes at once, mask each lane to $p$ and multiply the result by $v/p$. Each lane contributes either zero or $v$ in the same lane; there is no overlap or carry. If $v=0$, nothing changes.
- The search starts with the pairs $(e_i,A_i)$ in adjacent lanes. The first four ternary choices partition the words into 81 disjoint jobs. For each job the code checks exact agreement with the corresponding part of the table. A completed word of rank below 14 would return a sentinel outside the legal word range.
- For each survivor the second file checks the supplied seven packed vectors for linear independence, valid bit ranges and zero product under every row of $A_\mu$. They are therefore a basis by the rank-14 check. The parity calculation xors shifts by 1, 2, 4, 8 and 16 and retains only the low bit in each lane; it reads precisely that lane's 32 bits.
- It checks the exhibited spanning triple, then checks every unordered triple for the two-axis implication, by testing whether any site has three pairwise different letters. It also checks simplicity and the displayed local-complementation coloring. The aggregate counts 148 and 769 come from the C++ checker; they are not needed by the Lean certificate.

## Reproduction

From the directory containing these files, with a C++17 compiler supporting GCC-compatible bit intrinsics, Python 3.9+ and Lean 4.28.0 (Std only):

```sh
g++ -O3 -std=c++17 independent-verify.cpp -o verify
./verify
LEAN="$(command -v lean)" python3 check_lean.py
```

The Python driver splits the 81 kernel proof jobs into small imported modules to reduce peak memory. It reads only the two Lean sources, re-exports each job lemma from its own batch, and checks the aggregate result and witness module in a fresh temporary directory. It never reads the C++ output. To check the original monolithic source instead on a machine with sufficient memory:

```sh
lean -j1 -o LocalCoverSearch.olean LocalCoverSearch.lean
LEAN_PATH=. lean -j1 LocalCoverWitness.lean
```

## Context and limits

The source authors reported checking graphs through seven vertices. A related preprint by Li, Wu, Li and Zhu, [*Optimal Verification of Graph States with Minimal Measurement Settings*](https://arxiv.org/abs/2612.17315), studies among other things the optimal spectral gap and the settings needed at that gap. Attaining a prescribed optimal gap is a different objective from minimizing settings for **any positive** gap here. Searches for the original local-cover-number comparison did not identify an earlier resolution. This is a limited literature check, not evidence of priority. We do not assert that 21 is the smallest counterexample, nor that the equality of the last two invariants fails.

## Second, independent enumeration

`induced-crosscheck.cpp` groups complete settings by the set $S$ of vertices not assigned $Z$. Every compatible vector is zero outside $S$. Its remaining equations are given by the induced adjacency matrix $A[S,S]$ with the diagonal bits chosen independently (0 for $X$, 1 for $Y$). For each $S$ and diagonal assignment, this verifier processes the reduced system with the highest set bit as pivot; it skips completions once the partial reduced rank exceeds $|S|-7$. Rank of each surviving system, validity and independence of the computed kernel bases, and the triple span ranks are checked using separate elimination. This second algorithm reproduces the same 40 settings and triple counts. Compile it with `g++ -O3 -std=c++17 induced-crosscheck.cpp -o induced-crosscheck`, then run `./induced-crosscheck`.
