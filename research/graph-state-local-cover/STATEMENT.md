# Frozen question: the local cover number of a graph state

**Source.** N. Dangniam, Y.-G. Han and H. Zhu, [*Optimal verification of stabilizer states*](https://doi.org/10.1103/PhysRevResearch.2.043323), Physical Review Research **2**, 043323 (2020), [published PDF](https://journals.aps.org/prresearch/pdf/10.1103/PhysRevResearch.2.043323), [arXiv:2007.09713](https://arxiv.org/abs/2007.09713). See Eq. (75), Lemma 15, Eqs. (117)–(120), Eq. (124), Proposition 6 and Conjecture 1.

For a finite simple undirected graph $G$ on $n$ vertices, write $A$ for its binary adjacency matrix. A complete setting $\mu$ is a word in $\{X,Y,Z\}^n$. Define the binary matrix $A_\mu$ by choosing its row $i$ according to that site's letter:
$$
 Z:e_i,\qquad X:A_i,\qquad Y:e_i+A_i .
$$
All sums, spans, ranks and kernels are over $\mathbb F_2$. Use the following invariants:

- $\widetilde\chi(G)$ is the minimum cardinality of a set of settings $\mathcal M$ with $\sum_{\mu\in\mathcal M}\ker A_\mu=\mathbb F_2^n$.
- $\widetilde\chi_2(G)$ takes the same minimum subject to $|\{\mu_i:\mu\in\mathcal M\}|\le 2$ for each site $i$. The allowed pair may vary from site to site.
- $\chi_{\rm LC}(G)$ is the minimum chromatic number over graphs obtainable by local complementations, where a local complementation at $v$ toggles the edges between distinct neighbors of $v$.

**Conjecture 1.** For every such graph,
$$
\widetilde\chi(G)=\widetilde\chi_2(G)=\chi_{\rm LC}(G).
$$

The verification task asks for a positive spectral gap, not a fixed optimal gap. It is not limited to one globally prescribed pair of axes.
