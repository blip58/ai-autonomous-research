"""Deterministic exact spot checks for the branching corollary via direct allocations."""
from itertools import product
from math import comb
from random import Random
import sympy as S
x=S.symbols('x')
R=Random(72105)
def gamma(n):
    return S.Poly(sum(comb(n,2*j)*(comb(2*j,j)//(j+1))*x**j for j in range(n//2+1)),x)
G=[gamma(n) for n in range(32)]
for check in range(48):
    nu=R.randrange(4,8)
    E=[(j,R.randrange(j),1) for j in range(1,nu)]
    deg=[sum(a==j or b==j for a,b,_ in E) for j in range(nu)]
    feasible=[i for i,(a,b,_) in enumerate(E) if deg[a]<=2 and deg[b]<=2]
    if not feasible:
        # A valid heavy pendant extension of an arbitrary branched all-unit core.
        E.extend([(nu,nu-1,1),(nu+1,nu,2)])
        nu+=2
        feasible=[len(E)-1]
    E=[(a,b,2 if i==feasible[0] or (i in feasible and R.random()<.5) else w)
       for i,(a,b,w) in enumerate(E)]
    heavy={q for a,b,w in E if w==2 for q in (a,b)}
    b=[0 if i in heavy else R.randrange(0,4) for i in range(nu)]
    F=S.Poly(0,x)
    for z in product(*(range(w+1) for _,_,w in E)):
        sizes=b[:]
        for (u,v,w),k in zip(E,z):
            sizes[u]+=k;sizes[v]+=w-k
        acc=S.Poly(1,x)
        for n in sizes:acc*=G[n]
        F+=acc
    assert F.count_roots(-S.oo,0)==F.degree(),(E,b,F)
print('48 exact nonuniform translation checks including arbitrary branching and doubled cores')
