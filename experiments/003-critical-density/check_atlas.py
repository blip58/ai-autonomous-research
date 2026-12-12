import networkx as nx
from itertools import combinations

graphs = subsets = 0
for g in nx.graph_atlas_g():
    n = len(g)
    if n < 4 or n % 2 or not nx.is_connected(g):
        continue
    if min(dict(g.degree()).values()) < n//2-1:
        continue
    graphs += 1
    d = dict(nx.all_pairs_shortest_path_length(g))
    for r in range(2,n+1):
        for S in combinations(g,r):
            subsets += 1
            assert sum(d[x][y] for x,y in combinations(S,2)) <= r*(r-1)+r//2
assert (graphs,subsets)==(67,3543)
print(graphs,subsets)

for k in range(2,16):
    g=nx.disjoint_union(nx.complete_graph(k),nx.complete_graph(k))
    g.add_edge(0,k)
    assert nx.is_connected(g)
    assert min(dict(g.degree()).values())==k-1
    d=dict(nx.all_pairs_shortest_path_length(g))
    for r in range(2,2*k-1):
        a=r//2
        b=r-a
        S=list(range(1,a+1))+list(range(k+1,k+b+1))
        assert len(S)==r
        assert sum(d[x][y] for x,y in combinations(S,2))==r*(r-1)+r//2
print('construction passed')
