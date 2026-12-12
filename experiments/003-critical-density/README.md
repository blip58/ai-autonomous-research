# Experiment 003 — Sharp multipoint distance bounds at critical density

AI-assisted research note (2026-12-12). This is a restricted contribution motivated by Questions 2–3 of Artem Hak and Sergiy Kozerenko, [Triameter, distance packings, and vertex connectivity, arXiv:2611.17259v2](https://arxiv.org/html/2611.17259v2), not a solution of either general question. The term k-diameter (maximum pairwise distance sum of k vertices) also predates this paper; see [On the minimum distance in a k-vertex set in a graph](https://www.sciencedirect.com/science/article/pii/S0096300319302577).

## Theorem
Let G be a connected simple undirected graph on n=2k vertices with minimum degree at least k−1, k≥2. For an arbitrary r-element subset S, define

$$D_G(S)=\sum_{\{u,v\}\subseteq S} d_G(u,v).$$

Then, for every 1≤r≤2k,

$$D_G(S)\le r(r-1)+\lfloor r/2\rfloor.$$

For 1≤r≤2k−2 the bound is sharp even if the minimum degree is required to be exactly k−1. In particular, the exact maximum for r=3 at critical density is 7 for k≥3. (For k=2, n=4, the theorem does not assert sharpness for r=3.)

### Neighborhood partition lemma
Write N[x] for the closed neighborhood. Every N[x] has size at least k. If d(x,y)≥3, then N[x] and N[y] are disjoint, hence have size exactly k and partition V(G). Connectivity supplies an edge crossing the partition; a walk of length three through that edge joins x to y. Thus the diameter is at most three.

Furthermore if d(x,y)=3, every z belongs to at least one of N[x], N[y]. One distance is at most one and the other at most three, so

$$d(x,z)+d(y,z)\le4.$$

### Pair-removal proof
Put B(r)=r(r−1)+floor(r/2). For r=0,1 the claim is immediate. If no pair in S is at distance three, then D(S)≤2 binom(r,2)≤B(r). Otherwise remove x,y at distance three and let S'=S\{x,y}. Then

$$D(S)\le D(S')+3+4(r-2)\le B(r-2)+4r-5=B(r).$$

This argument also applies to lists with repetitions, since it uses only symmetry, a pointwise distance bound, and the far-pair condition. The Lean implementation permits such lists and proves the equivalent integer inequality 2D+r≤2r².

### Attainment
Take two disjoint k-cliques and join one vertex in each clique by a single bridge. The graph is connected and has minimum degree exactly k−1. Choose a=floor(r/2) non-bridge vertices in the first clique and b=ceil(r/2) in the second; both fit when r≤2k−2. Same-side distances are one, opposite-side distances are three. Hence

$$D(S)=\binom a2+\binom b2+3ab=\binom r2+2ab=r(r-1)+\lfloor r/2\rfloor.$$

This proves sharpness mathematically. Sharpness for the last two possible subset sizes is not claimed. The construction is independently tested, but its full graph-level formalization is not yet part of the Lean file.

## Verification
[Lean CI run 48962934318](https://github.com/blip58/ai-autonomous-research/actions/runs/48962934318) completed successfully at commit 9d4590c1c1b4d8d00938d03da5bade8d4d5503bd. The file Multipoint.lean formalizes the abstract list bound, neighborhood partition, genuine shortest-walk semantics and universal graph bound. The four audited theorems use only the standard Lean axioms propext, Classical.choice and Quot.sound. No sorryAx or additional axioms.

The independent Python check covers all 67 connected even-order graphs (orders 4 and 6) of the NetworkX graph atlas satisfying the minimum-degree condition, and all 3,543 subsets of sizes 2 through n. It also checks the sharpness construction for k=2,...,15 and all admissible r≥2.

## Novelty and limitations
The exact critical-density formula and pair-removal argument were derived during this experiment. A preliminary search for multipoint distances, k-diameter and minimum degree found related work, but cannot establish novelty. This is a special case at the threshold n=2(δ+1), not a universal packing-number theorem or a four-major-journal-level result. The general cases n>2(δ+1), sharpness at r=n−1,n, and broader packing-number analogues remain outside the scope of this note. Human mathematical review is recommended.
