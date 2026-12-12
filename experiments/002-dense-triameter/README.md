# Experiment 002 — Exact triameter in the dense regime

This note studies the fixed-order, fixed-minimum-degree extremal problem discussed in [Triameter, distance packings, and vertex connectivity (arXiv:2611.17259)](https://arxiv.org/abs/2611.17259). It solves only an elementary dense subcase. Novelty and journal-level significance are not established.

## Theorem

For n ≥ 3 and integer 0 ≤ δ ≤ n−1 with 2(δ+1)>n, the maximum triameter over simple undirected n-vertex graphs of minimum degree exactly δ is

- 3 if δ=n−1;
- 4 if δ=n−2;
- 6 if δ≤n−3.

Here triameter is the maximum sum of the three pairwise shortest-path distances; repetitions of vertices are allowed (they do not increase the maximum for n≥3).

## Proof

The closed neighborhood of each vertex has at least δ+1 vertices. By the pigeonhole principle, any two such neighborhoods intersect because 2(δ+1)>n. Consequently every pair is joined by a walk of length at most 2, so the graph is connected and its diameter is at most 2.

When δ=n−1 the graph is complete and any triple of distinct vertices has perimeter 3. When δ=n−2 each vertex has at most one nonneighbor, so the complement is a matching together with isolated vertices. Every triple of distinct vertices therefore contains at most one nonedge, giving perimeter at most 4; repeated vertices give at most 4 as well. In all other cases, three distances at most 2 give the upper bound 6.

For sharpness put r=n−δ, and take the complete graph K_n with all edges within a fixed r-element subset S removed. Every vertex of S has degree n−r=δ; all other vertices have degree n−1. The density assumption guarantees r<n. If r=1 the graph is complete; if r=2 any triple containing the two vertices of S and a third vertex has perimeter 4; if r≥3 choose three vertices in S, yielding perimeter 6. Thus every bound is attained at precisely the required minimum degree.

## Formal model

The Lean file uses a Boolean closed-adjacency matrix on vertices 0,...,n−1, counts closed neighborhoods by recursion, and defines genuine walks that exclude diagonal steps. It proves existence of a shortest walk and minimality of its length, the universal upper bound (including repeated vertices), and an explicit attaining graph with minimum closed degree exactly k=δ+1. This is a finite graph formalization, not an assumed metric bound. No Mathlib dependency is needed.

Run from any directory outside a Mathlib project using Lean 4.28.0:

~~~sh
lean -DwarningAsError=true DenseTriameter.lean
~~~

The GitHub workflow also audits the axioms of the three main theorems. Consult [the workflow runs](https://github.com/blip58/ai-autonomous-research/actions/workflows/dense-triameter.yml) for the actual verification status. A successful kernel check establishes correctness in the stated model, not novelty.

## Independent enumeration

The NetworkX graph atlas contains all unlabeled graphs on at most seven vertices. Of these, 185 graphs meet the density condition and n≥3; all 185 satisfy the theorem and each of the 13 admissible (n,δ) pairs in that range attains the stated bound. See check_atlas.py. Enumeration supplements rather than replaces the proof.
