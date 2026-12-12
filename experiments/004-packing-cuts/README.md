# Experiment 004 — Asymptotically sharp multipoint distance bounds from distance packings

AI-assisted mathematical research note, 2026-12-12. No density, order, or connectivity-strength hypothesis beyond connectedness. This establishes an optimal leading coefficient, not the exact finite extremum for every parameter or a claim of priority.

## 1. Statement

Let G be a finite connected simple undirected graph and k≥1 an integer. Its k-packing number h=ρ_k(G) is the maximum number of vertices with all distinct pairwise distances greater than k. For a set S of r≥2 vertices write D_G(S) for the sum of its unordered pairwise shortest-path distances. Set C=binom(r,2) and B=floor(r²/4). Define F_k(r,h) as the maximum of D_G(S) over such graphs and r-element sets with ρ_k(G)=h; graph order is unrestricted.

**Theorem A.** For every k≥1, h≥1 and r≥2,

    C + ((k+1)h−2) B ≤ F_k(r,h) ≤ 2k C + (k+1)(h−1) B.

In particular the limit of F_k(r,h)/h, with k and r fixed and h tending to infinity, is (k+1)B. No smaller leading coefficient can hold with a fixed additive error. The finite difference between the upper and lower bounds is (2k−1)C−(k−1)B, independent of h.

For comparison, Hak–Kozerenko's [Theorem 1.1](https://arxiv.org/html/2611.17259v2) gives the exact three-point bound 2(k+1)h+k−2. Summing it over the triples of S gives D_G(S)≤r(r−1)[2(k+1)h+k−2]/6 for r≥3. Our coefficient is strictly smaller for r≥5; for r=3,4 the leading coefficients coincide. The smaller of the two upper bounds may be used for finite h. For r=2 the classical geodesic packing argument gives the exact diameter bound (k+1)h−1. For h=1 the packing definition directly gives D_G(S)≤k C.

## 2. Connected packing and tree-cut proof

Start from an arbitrary center. As long as some vertex lies at distance greater than k from all chosen centers, take a path from a chosen center to that vertex. At its first exit from the union of the closed k-balls, the distance from the center set is exactly k+1: distance to a fixed set changes by at most one along an edge. Add this new vertex as a center and connect it to one old center at distance k+1. The center set remains a k-packing. The process stops with a k-cover P of m≤h centers. The recorded connections form an auxiliary tree T with m−1 edges. Each tree edge corresponds to a distance k+1 in G.

Assign each terminal x to a center π(x) at distance ≤k. For every pair,

    d_G(x,y) ≤ 2k+(k+1)d_T(π(x),π(y)).

Removing a tree edge e partitions the projected terminals into two groups of sizes a_e and r−a_e, counting multiplicity if projections coincide. The identity

    sum_{unordered terminal pairs} d_T(π(x),π(y)) = sum_{e in E(T)} a_e(r−a_e)

follows by counting exactly the cuts traversed by each unique tree path. Every product is at most B. Summation yields D_G(S)≤2k C+(k+1)(m−1)B≤2k C+(k+1)(h−1)B.

The same proof works for connected integer-valued pseudometrics with unit-step connectivity, not just graph metrics. The Lean proof constructs a list of Boolean cuts recursively as centers are attached, eliminating any need to assume a tree-metric inequality.

## 3. Finite extremal family and optimal coefficient

Put L=(k+1)h−1. Start with a path on positions 0,...,L. Replace each position by a nonempty clique; join all pairs from consecutive bags, with no additional edges between distinct bags. At least floor(r/2) vertices are placed in the first bag and ceil(r/2) in the last; singleton internal bags suffice. The Lean witness instead uses r+1 vertices per bag to simplify the finite model.

Distances between different positions are exactly their index difference: each edge changes the index by at most one, and an index-monotone walk of that length exists. Distinct vertices in the same bag have distance one. Divide the positions into h consecutive blocks of k+1 positions. Every two vertices in a block have distance at most k, so the packing number is at most h. Choosing one vertex at each position 0,k+1,...,(h−1)(k+1) proves the reverse inequality. The packing number is exactly h.

Take a=floor(r/2) distinct first-bag vertices and b=ceil(r/2) distinct last-bag vertices. Their distance sum is

    binom(a,2)+binom(b,2)+Lab = C+(L−1)ab = C+((k+1)h−2)B.

Thus the two-sided inequality holds for all parameters. Bounded integer objective values and the existence of this family justify the maximum in the definition of F. Dividing both bounds by h proves the limit. The Lean finite witness formalizes the packing upper and lower certificates and exact distance sum; a separate rational-coefficient theorem is also included in the source. The graph interpretation of the finite path-blow-up metric is given above.

## 4. Structural stability theorem (mathematical proof)

**Theorem B.** Assume r≥4 and define the nonnegative deficit Δ=2k C+(k+1)(h−1)B−D_G(S). For the greedy packing tree above:

- At least h−1−Δ/(k+1) tree edges are balanced, meaning both components contain at least floor(r/2) projected terminals (with multiplicity).
- All balanced edges, if nonempty, form one path in T.
- If that path is nonempty, there are disjoint subsets S_−, S_+ of S with at least floor(r/2) vertices each, such that every within-group distance is ≤2k+Δ and every between-group distance is ≥2k+(k+1)(h−1)−2Δ.
- Whether or not balanced edges exist, max_{x,y in S} d_G(x,y) ≥ 2k+(k+1)(h−1)−2Δ.

Proof. For each terminal pair define its nonnegative slack s_xy=2k+(k+1)d_T(πx,πy)−d_G(x,y). The exact deficit identity is

    Δ=(k+1)[(h−m)B + sum_e (B−a_e(r−a_e))] + sum_{x<y} s_xy.

All terms are nonnegative integers. If b is the number of balanced edges, each of the m−1−b other cuts has deficiency at least 1. Since B≥1, the identity gives b≥h−1−Δ/(k+1), and each individual pair slack is ≤Δ.

Let t=floor(r/2). If two balanced edges are separated by an intermediate edge, each side of the intermediate edge contains an outer component of one of the balanced cuts, each with at least t terminals. Hence the intermediate edge is also balanced. No vertex can meet three balanced edges: their three away-from-the-vertex components would contain at least 3t>r terminals, which holds for r≥4. The balanced edges therefore form a path. Remove its first and last edges; let the outer components be A and Z (when the path has one edge, use the two sides of that edge). These are disjoint, contain at least t projected terminals apiece, and contain only non-balanced edges. Their projected terminals define S_− and S_+. In either outer component the tree distance is at most m−1−b≤Δ/(k+1). This proves the within-group bound. Any cross-group tree path contains all b balanced edges; subtracting at most Δ of slack gives the cross-group bound. If b=0, choose any pair; its slack gives d_G(x,y)≥2k−Δ, which is at least the asserted lower bound because Δ≥(k+1)(h−1). This proves the last assertion.

**Corollary (asymptotic two-cluster structure).** Fix k and r≥4. In any sequence with h→∞ and D_G(S)/h→(k+1)B, the deficit is o(h). All but at most one terminal split into two groups of sizes at least floor(r/2), with within-group distances o(h) and cross-group distances (k+1)h−o(h). The upper side of the last assertion follows from the geodesic diameter bound d≤(k+1)h−1: a geodesic of length at least (k+1)h contains h+1 vertices spaced k+1 apart, a contradiction. For even r no exceptional terminal is needed.

This stability theorem is proved in ordinary mathematical language and independently tested. The tree-path structural argument in Section 4 is not yet fully formalized in Lean. It is intentionally distinguished from the kernel-checked two-sided result.

## 5. Verification and scope

- The Lean source defines a connected integer metric, recursive pair sum, balanced cut capacity, connected greedy packing, cut certificate and universal bound, and constructs a finite line metric with an exact packing size and r distinct terminals attaining the lower bound.
- The proof model requires unit-step connectivity, symmetry, triangle inequality and a zero diagonal; the shortest-path metric of any connected unweighted graph satisfies these assumptions. The Lean code does not formalize the graph-to-metric correspondence using Mathlib's graph definitions.
- See VERIFICATION.md for immutable CI links, actual kernel audit and exact test counts.
- All main mathematical claims should be read with their stated parameter ranges. A sharp leading coefficient is not a claim that the displayed finite upper bound is attained.

## 6. Literature and novelty audit

1. Artem Hak and Sergiy Kozerenko, [Triameter, distance packings, and vertex connectivity](https://arxiv.org/html/2611.17259v2), arXiv:2611.17259v2 (6 Dec 2026), especially Theorem 1.1 and §7 (multipoint questions).
2. Peter Dankelmann, [Average distance and generalised packing in graphs](https://doi.org/10.1016/j.disc.2010.05.006), Discrete Mathematics 310 (2010), 2334–2344. Its abstract explicitly establishes average-distance upper bounds in terms of distance packing numbers, asymptotically sharp up to additive constants. This related work must be examined in full before asserting novelty; only its abstract/bibliographic record was accessible during this experiment.
3. Peter Dankelmann, [Average distance in weighted graphs](https://www.sciencedirect.com/science/article/pii/S0012365X11000586), related weighted-distance techniques.

Connected packing covers and tree-cut identities are standard techniques. This note focuses on arbitrary designated terminal subsets, the sharp coefficient in the packing number, and a quantitative structural consequence. No exhaustive literature review, independent peer review, or top-journal-level claim has been established. The exact finite extremum for general k,h,r is still outside the scope of the theorem.