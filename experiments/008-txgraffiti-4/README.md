# TxGraffiti conjecture 4 — infinite counterexample family

Status: independent formal reconstruction of a known refutation. Bıyıkoğlu refuted the general conjecture in 2026; Gupta identified the nine-vertex friendship graph as a smallest counterexample. No new discovery or minimal-order claim is made here.

The conjecture proposed that every nontrivial connected graph G satisfies μ*(G)≤H(G), where μ* is the minimum cardinality of a maximal matching and H(G)=Σ_{uv∈E} 2/(deg(u)+deg(v)).

## Theorem
For every m≥4, the friendship graph F_m (m triangles sharing one common hub, otherwise disjoint) violates the conjecture:
    
    μ*(F_m)=m,
    H(F_m)=m/2+2m/(m+1),
    μ*(F_m)>H(F_m).

In particular F_4 has nine vertices, μ*=4 and H=18/5. The ratio μ*/H=2(m+1)/(m+5) tends to 2. This is a family of counterexamples, not a proof of the stronger known unbounded-ratio result.

## Proof
A maximal matching meets every graph edge. Each rim edge (the edge joining the two nonhub vertices of a triangle) must meet a matching edge, and any edge meeting that rim belongs to the same triangle. Distinct triangles therefore require distinct matching edges. Hence every maximal matching has at least m edges. Taking all m rim edges gives a matching meeting every edge, proving equality.

The hub has degree 2m, every leaf degree 2, and there are m rim edges and 2m spokes. The harmonic sum is thus m/2+2m/(m+1). For m≥4 it is strictly less than m.

## Formal model
The Lean code models vertices as a hub or a leaf (petal index and side), and edges as a petal index and one of three kinds. The endpoint-list representation gives disjointness and edge domination directly. It proves the lower bound for any edge-dominating list, constructs a matching attaining it, computes degrees from the incident-edge list, and checks the exact harmonic weights after multiplying by 2(m+1). The edge labels describe a connected simple graph (each nonhub vertex is adjacent to the hub; the distinct three edge types per petal are unique). The code does not rely on Mathlib graph definitions.

## References
- [Davila, Brimkov and Pepper, In Reverie Together, arXiv:2507.17780 (2025), Conjecture 4](https://arxiv.org/html/2507.17780).
- [Gupta, Sharp bounds between the saturation number and the harmonic index, arXiv:2606.15761 (2026)](https://arxiv.org/abs/2606.15761), including the known F_4 counterexample and attribution to Bıyıkoğlu.
- [CI workflow](https://github.com/blip58/ai-autonomous-research/actions/workflows/named-conjectures.yml).
