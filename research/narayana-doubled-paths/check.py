"""Independent direct allocation versus transfer; exact arithmetic only."""
from itertools import product
from math import comb
import sympy as S
x,y,t=S.symbols("x y t")
def gamma(n):
    return sum(comb(n,2*j)*(comb(2*j,j)//(j+1))*x**j for j in range(n//2+1))
T=S.Matrix([[gamma(i+2-j) for j in range(3)] for i in range(3)])
Den=1-3*(1+x)*t+(x*x-6*x)*t*t+x**3*t**3
Rev=1-3*(1+y)*t+(1-6*y)*t*t+t**3
I=S.eye(3)
assert S.expand((I-t*T).det()-Den)==0
assert S.expand(Den.subs({x:1/y,t:t*y},simultaneous=True)-Rev)==0
pairs=[(S.Matrix([[1,0,0]]),S.Matrix([0,0,1])),(S.Matrix([[1,1,0]]),S.Matrix([0,0,1])),(S.Matrix([[1,1,0]]),S.Matrix([0,1,1]))]
nums=[t-x*t*t,2*t+x*t*t,1+(1-2*x)*t-(x+x*x)*t*t]
for (a,b),z in zip(pairs,nums):
    assert S.expand((a*(I-t*T).adjugate()*b)[0]-z)==0
profiles=0
# Pure coefficient tuples kept compact for direct enumeration.
G=[tuple(comb(n,2*j)*(comb(2*j,j)//(j+1)) for j in range(n//2+1)) for n in range(5)]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):c[i+j]+=v*w
    return c
def direct(q,w):
    degree=sum(w)//2; out=[0]*(degree+1)
    for a in product(*(range(e+1) for e in w)):
        n=[0]*q
        for i,(e,k) in enumerate(zip(w,a)):n[i]+=k;n[i+1]+=e-k
        z=[1]
        for j in n:z=mul(z,G[j])
        for j,jj in enumerate(z):out[j]+=jj
    return S.Poly.from_list(out[::-1],x)
for tails,(a,b) in enumerate(pairs):
    A=a
    for n in range(1,31):
        A=(A*T).applyfunc(S.expand)
        P=S.Poly(S.expand((A*b)[0]),x)
        assert P.degree() == n-1+(tails==2)
        if n<=7:
            W=[2]*(n-1)
            if tails>=1: W=[1]+W
            if tails==2:W.append(1)
            assert P==direct(n+tails,W)
        assert P.count_roots(-S.oo,0)==P.degree(),(tails,n)
        assert S.gcd(P,P.diff()).degree()==0,(tails,n)
        profiles+=1
print(f"{profiles} exact Sturm profiles; 21 matched direct split enumeration; three cofactor identities verified.")
