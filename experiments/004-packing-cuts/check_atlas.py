"""Exact small-graph audit and finite path-blow-up witnesses for Experiment 004."""
from itertools import combinations
from math import comb
import networkx as nx


def packing(g, d, k):
    far = nx.Graph()
    far.add_nodes_from(g)
    far.add_edges_from((x, y) for x, y in combinations(g, 2) if d[x][y] > k)
    return max(map(len, nx.find_cliques(far)))


def energy(d, S):
    return sum(d[x][y] for x, y in combinations(S, 2))


def upper(k, h, r):
    return 2*k*comb(r, 2)+(k+1)*(h-1)*(r*r//4)


def cover_tree(g, d, k):
    root = next(iter(g))
    C = [root]
    T = nx.Graph()
    T.add_node(root)
    while any(min(d[x][c] for c in C)>k for x in g):
        z = next(x for x in g if min(d[x][c] for c in C)==k+1)
        p = next(c for c in C if d[z][c]==k+1)
        assert all(d[z][c]>k for c in C)
        T.add_edge(z,p)
        C.append(z)
    return C,T,{x:min(C,key=lambda c:d[x][c]) for x in g}


def check_stability(g,d,k,h,S,C,T,project):
    r=len(S)
    cap=r*r//4
    delta=upper(k,h,r)-energy(d,S)
    td=dict(nx.all_pairs_shortest_path_length(T))
    slack=sum(2*k+(k+1)*td[project[x]][project[y]]-d[x][y] for x,y in combinations(S,2))
    assert all(2*k+(k+1)*td[project[x]][project[y]]>=d[x][y] for x,y in combinations(S,2))
    deficits=0
    balanced=[]
    for u,v in list(T.edges()):
        T.remove_edge(u,v)
        A=nx.node_connected_component(T,u)
        a=sum(project[x] in A for x in S)
        T.add_edge(u,v)
        deficits += cap-a*(r-a)
        if a*(r-a)==cap:
            balanced.append((u,v))
    assert delta==(k+1)*((h-len(C))*cap+deficits)+slack
    if r>=4:
        B=nx.Graph();B.add_edges_from(balanced)
        if balanced:
            assert nx.is_connected(B) and max(dict(B.degree()).values())<=2
        assert (k+1)*(h-1-len(balanced))<=delta
        assert max(d[x][y] for x,y in combinations(S,2))>=2*k+(k+1)*(h-1)-2*delta
        if balanced:
            path=nx.shortest_path(B,*[x for x in B if B.degree(x)==1])
            T.remove_edge(path[0],path[1]); A=nx.node_connected_component(T,path[0]);T.add_edge(path[0],path[1])
            T.remove_edge(path[-2],path[-1]);Z=nx.node_connected_component(T,path[-1]);T.add_edge(path[-2],path[-1])
            X=[x for x in S if project[x] in A];Y=[x for x in S if project[x] in Z]
            assert len(X)>=r//2 and len(Y)>=r//2
            assert len(set(X)&set(Y))==0
            assert all(d[x][y]<=2*k+delta for L in [X,Y] for x,y in combinations(L,2))
            assert all(d[x][y]>=2*k+(k+1)*(h-1)-2*delta for x in X for y in Y)
        return bool(balanced)
    return False


def atlas():
    Gcount=cases=subsets=comparisons=stability=balanced_cases=0
    for g in nx.graph_atlas_g():
        n=len(g)
        if n<2 or not nx.is_connected(g):continue
        Gcount+=1
        d=dict(nx.all_pairs_shortest_path_length(g))
        vals={r:max((energy(d,S),S) for S in combinations(g,r)) for r in range(2,n+1)}
        subsets+=2**n-n-1
        for k in range(1,max(max(x.values()) for x in d.values())+1):
            h=packing(g,d,k);cases+=1
            C,T,project=cover_tree(g,d,k)
            assert len(C)<=h
            for r,(D,S) in vals.items():
                assert D<=upper(k,h,r)
                comparisons+=1
                if r>=4:
                    stability+=1
                    balanced_cases+=check_stability(g,d,k,h,S,C,T,project)
    print(f'atlas graphs={Gcount}; graph/k cases={cases}; subsets={subsets}; bounds={comparisons}; stability={stability}; nonempty balanced path={balanced_cases}')


def witnesses():
    count=stability=balanced_cases=0
    for k in range(1,5):
        for h in range(1,13):
            L=(k+1)*h-1
            for r in range(2,13):
                a=r//2;b=r-a
                # Replace each end of a path by a clique, retain singleton internal bags.
                g=nx.Graph();bags=[[(i,0)] for i in range(L+1)]
                bags[0]=[(0,i) for i in range(a)]
                bags[-1]=[(L,i) for i in range(b)]
                for bag in bags:
                    g.add_nodes_from(bag);g.add_edges_from(combinations(bag,2))
                for A,B in zip(bags,bags[1:]):g.add_edges_from((x,y) for x in A for y in B)
                d=dict(nx.all_pairs_shortest_path_length(g));S=bags[0]+bags[-1]
                assert energy(d,S)==comb(r,2)+(L-1)*(r*r//4)
                # Packing certificate: at most one per block of k+1 positions,
                # and choosing positions 0,k+1,...,(h-1)(k+1) attains h.
                block={x:x[0]//(k+1) for x in g}
                assert len(set(block.values()))==h
                assert all(d[x][y]<=k for x,y in combinations(g,2) if block[x]==block[y])
                P=[bags[i][0] for i in range(0,L+1,k+1)]
                assert len(P)==h and all(d[x][y]>k for x,y in combinations(P,2))
                count+=1
                if r>=4:
                    C,T,project=cover_tree(g,d,k)
                    stability+=1
                    balanced_cases+=check_stability(g,d,k,h,S,C,T,project)
    print(f'lower witnesses={count}; stability={stability}; nonempty balanced path={balanced_cases}')


if __name__=='__main__':
    atlas()
    witnesses()
