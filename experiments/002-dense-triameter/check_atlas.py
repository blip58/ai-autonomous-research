"""Independent exhaustive check of the NetworkX graph atlas (n <= 7)."""
import networkx as nx
from itertools import combinations
from collections import defaultdict

counts = defaultdict(int)
maxima = defaultdict(int)
for g in nx.graph_atlas_g():
    n = len(g)
    if n < 3:
        continue
    delta = min(dict(g.degree()).values())
    if 2 * (delta + 1) <= n:
        continue
    D = dict(nx.all_pairs_shortest_path_length(g))
    t = max(D[a][b] + D[b][c] + D[a][c] for a, b, c in combinations(g, 3))
    bound = 3 if delta == n - 1 else 4 if delta == n - 2 else 6
    assert t <= bound
    counts[n, delta] += 1
    maxima[n, delta] = max(maxima[n, delta], t)
for (n, delta), c in sorted(counts.items()):
    bound = 3 if delta == n - 1 else 4 if delta == n - 2 else 6
    assert maxima[n, delta] == bound
    print(n, delta, c, maxima[n, delta])
assert sum(counts.values()) == 185
assert len(counts) == 13
print("185 graphs, 13 parameter pairs, no counterexamples")
