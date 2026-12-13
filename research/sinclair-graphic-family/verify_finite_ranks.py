"""Independent exact-Q flat-lattice cyclic space calculation, no dependencies."""
from fractions import Fraction
from math import comb
from argparse import ArgumentParser

def binom(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def comparison(t):
    s=t-2
    r=s+3
    B=lambda j:binom(s-1,j)
    I=lambda j:min(B(j),B(j-1))
    h0,hb=[],[]
    for d in range(r+1):
        ea=sum(c*binom(s,r-d-j) for j,c in enumerate([1,6,6,1]))
        eb=sum(c*binom(s,r-d-j) for j,c in enumerate([1,6,7,1]))
        od=s*(B(d-1)+3*B(d-2)+B(d-3))
        h0.append(ea+od)
        hb.append(eb+od+s*(I(d-1)+2*I(d-2)))
    return h0,hb

def verify(t):
    n=t+2
    edges=[(u,v) for u in range(2) for v in range(2,n)]+[(0,1),(2,3)]
    def merge(P,u,v):
        a,b=P[u],P[v]
        if a==b:return None
        a,b=min(a,b),max(a,b)
        return tuple(a if x==b else x for x in P)
    levels=[{tuple(range(n))}]
    while len(levels[-1])!=1 or len(levels)==1 or len(set(next(iter(levels[-1]))))!=1:
        levels.append({R for P in levels[-1] for u,v in edges if (R:=merge(P,u,v)) is not None})
    levels=[sorted(S) for S in levels]
    r=len(levels)-1
    cover=[]
    for k in range(r):
        loc={P:j for j,P in enumerate(levels[k+1])}
        cov=[]
        for P in levels[k]:
            row=[None if (R:=merge(P,u,v)) is None else loc[R] for u,v in edges]
            nout=sum(j is not None for j in row)
            cov.append((row,Fraction(k+1,nout)))
        cover.append(cov)
    def propagate(radial):
        basis=[{0:Fraction(1)}]
        rank=[1]
        for k in range(r-1,-1,-1):
            cov=cover[k]
            nxt={}
            def insert(vec):
                while vec:
                    lead=min(vec)
                    coef=vec[lead]
                    if lead not in nxt:
                        nxt[lead]={i:x/coef for i,x in vec.items()}
                        return
                    for i,x in nxt[lead].items():
                        y=vec.get(i,0)-coef*x
                        if y:vec[i]=y
                        else:vec.pop(i,None)
            for vec in basis:
                ys=[]
                for a in range(len(edges)):
                    ys.append({i:vec[j] for i,(row,_) in enumerate(cov)
                               if (j:=row[a]) is not None and j in vec})
                for yy in ys:insert(yy.copy())
                if radial:
                    dz={}
                    for yy in ys:
                        for i,c in yy.items(): dz[i]=dz.get(i,0)+c
                    insert({i:c*cov[i][1] for i,c in dz.items() if c})
                if len(nxt)==len(cov):break
            basis=list(nxt.values())
            rank.append(len(basis))
        return rank
    actual=propagate(False),propagate(True)
    expected=comparison(t)
    if actual!=expected:raise AssertionError((t,actual,expected))
    print(t,*actual,flush=True)

if __name__=='__main__':
    args=ArgumentParser()
    args.add_argument('t',type=int,nargs='*',default=[3,4,5,6])
    for t in args.parse_args().t:verify(t)
